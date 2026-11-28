#!/usr/bin/env python3
"""Proposes the resource budgets of the test suites from calibration runs.

A calibration run (`-Dcalibrate=<dir>`, see `Budgets.scala` in the integration tests) writes, for each
benchmark of each suite and each solver, what the benchmark needed: the resources of its largest
check, its most unrollings, and the same for the queries of the termination checker. This script reads
one or more such runs, and writes the budget of each suite to `frontends/benchmarks/budgets`:

- the budget of a suite is a margin over the most that one of its benchmarks needed, apart from
- at most 5 overrides: the benchmarks that need much more than the others, which get their own limits.

With several runs (such as a second one with `-Dcalibrate-id-shift`, which numbers the identifiers
differently), what a benchmark needs is the most over the runs, and the report shows how much it
varies between them (the spread).

    scripts/propose-budgets.py [--margin 2] [--gap 2] [--out frontends/benchmarks/budgets] \
        [--report report.md] RUN_DIR [RUN_DIR ...]
"""

import argparse
import json
import math
import os
import sys
from collections import defaultdict

MAX_OVERRIDES = 5
MILLION = 1_000_000

# The limits of the termination checker's queries for --termination-work=1, see
# `TerminationWork` in core/src/main/scala/stainless/termination/package.scala
BASE_TERMINATION_RLIMIT = {"smt-z3": 5, "smt-cvc5": 1}
BASE_TERMINATION_UNROLL_BOUND = 8


def has_rlimit(solver):
    return solver == "smt-cvc5" or "z3" in solver


def base_termination_rlimit(solver):
    return BASE_TERMINATION_RLIMIT.get(solver, BASE_TERMINATION_RLIMIT["smt-z3"])


def load_runs(dirs):
    """{(suite, solver): {benchmark: [usage of each run]}}"""
    usages = defaultdict(lambda: defaultdict(list))
    for d in dirs:
        for root, _, files in os.walk(d):
            for f in sorted(files):
                if not f.endswith(".json"):
                    continue
                with open(os.path.join(root, f)) as fh:
                    u = json.load(fh)
                usages[(u["suite"], u["solver"])][u["benchmark"]].append(u)
    return usages


def needs(u, solver, margins=(1.0, 1.0)):
    """What the benchmark of usage `u` needs, in the units of the budget: the rlimit in millions, the
    unroll bound, and the termination work. With `margins`, the margins of the resources and of the
    unrollings are included, as the termination work combines both."""
    margin, unroll_margin = margins
    n = {}
    # The resource limit also bounds the termination checker's queries, whose limit is the lowest of
    # --z3-rlimit (or --cvc5-rlimit) and of the one that --termination-work gives
    resources = [u[k] for k in ("resources", "terminationResources") if u.get(k) is not None]
    if resources:
        n["rlimit"] = max(resources) / MILLION * margin
    if u.get("unrollings") is not None:
        n["unrollBound"] = u["unrollings"] * unroll_margin
    work = []
    if u.get("terminationResources") is not None:
        work.append(u["terminationResources"] / (base_termination_rlimit(solver) * MILLION) * margin)
    if u.get("terminationUnrollings") is not None:
        work.append(u["terminationUnrollings"] / BASE_TERMINATION_UNROLL_BOUND * unroll_margin)
    if work:
        n["terminationWork"] = max(work)
    return n


def limit(dim, need):
    """The limit of `need`, which includes its margin."""
    if dim in ("rlimit", "unrollBound"):
        return max(1, math.ceil(need))
    # The termination work is 1 unless the suite needs more, as its base limits were chosen for it
    return max(1.0, math.ceil(need * 4) / 4)


def outliers(ranked, gap):
    """The number of benchmarks at the top of `ranked` (needs in decreasing order) that need at least
    `gap` times more than all the others: the largest such number that is at most MAX_OVERRIDES."""
    k = 0
    for j in range(1, min(MAX_OVERRIDES, len(ranked) - 1) + 1):
        if ranked[j - 1][1] >= gap * ranked[j][1] and ranked[j][1] > 0:
            k = j
    return k


def propose(per_benchmark, gap):
    """The budget and overrides of a suite with `solver`, from the needs of each benchmark."""
    dims = ["rlimit", "unrollBound", "terminationWork"]
    ranked = {}
    for dim in dims:
        r = sorted(((b, n[dim]) for b, n in per_benchmark.items() if dim in n),
                   key=lambda bn: (-bn[1], bn[0]))
        if r:
            ranked[dim] = r
    ks = {dim: outliers(r, gap) for dim, r in ranked.items()}

    def overridden():
        return {b for dim, k in ks.items() for b, _ in ranked[dim][:k]}

    # At most MAX_OVERRIDES benchmarks, by giving up the outliers of the dimension with the most
    while len(overridden()) > MAX_OVERRIDES:
        dim = max(ks, key=lambda d: ks[d])
        ks[dim] -= 1

    budget = {}
    for dim, r in ranked.items():
        rest = r[ks[dim]:]
        if rest:
            budget[dim] = limit(dim, rest[0][1])
    overrides = {}
    for b in sorted(overridden()):
        o = {}
        for dim, r in ranked.items():
            if b in dict(r[:ks[dim]]):
                needed = limit(dim, per_benchmark[b][dim])
                if needed > budget.get(dim, 0):
                    o[dim] = needed
        if o:
            overrides[b] = o
    return budget, overrides


def spread(runs, solver):
    """For each dimension, how much more the run that needed the most needed than the one that needed
    the least."""
    s = {}
    all_needs = [needs(u, solver) for u in runs]
    for dim in ["rlimit", "unrollBound", "terminationWork"]:
        values = [n[dim] for n in all_needs if dim in n]
        if len(values) > 1 and min(values) > 0:
            s[dim] = max(values) / min(values)
    return s


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("runs", nargs="+", help="the directories of the calibration runs")
    ap.add_argument("--margin", type=float, default=2.0,
                    help="the margin of a resource limit over the resources that are needed")
    ap.add_argument("--unroll-margin", type=float, default=1.25,
                    help="the margin of an unroll bound over the unrollings that are needed")
    ap.add_argument("--gap", type=float, default=2.0,
                    help="how many times more than the others a benchmark needs to get an override")
    ap.add_argument("--out", default="frontends/benchmarks/budgets", help="where to write the budgets")
    ap.add_argument("--report", help="where to write the report (Markdown), instead of the standard output")
    args = ap.parse_args()

    usages = load_runs(args.runs)
    if not usages:
        sys.exit(f"No calibration results in {', '.join(args.runs)}")

    budgets = defaultdict(lambda: {"budgets": {}, "overrides": {}})
    lines = ["# Proposed budgets", "",
             f"Runs: {len(args.runs)}, margin {args.margin} on the resources and {args.unroll_margin} on the "
             f"unrollings, gap for an override {args.gap}. The needs below include the margins.", ""]

    for (suite, solver), benchmarks in sorted(usages.items()):
        if not has_rlimit(solver):
            continue
        per_benchmark = {}
        inconclusive = []
        spreads = []
        for b, runs in sorted(benchmarks.items()):
            merged = {}
            for u in runs:
                for dim, v in needs(u, solver, (args.margin, args.unroll_margin)).items():
                    merged[dim] = max(v, merged.get(dim, v))
            per_benchmark[b] = merged
            if any(u["inconclusive"] > 0 for u in runs):
                inconclusive.append((b, max(u["inconclusive"] for u in runs)))
            for dim, s in spread(runs, solver).items():
                spreads.append((s, dim, b))

        budget, overrides = propose(per_benchmark, args.gap)
        budgets[suite]["budgets"][solver] = budget
        for b, o in overrides.items():
            budgets[suite]["overrides"].setdefault(b, {})[solver] = o

        lines.append(f"## {suite}, {solver}")
        lines.append("")
        lines.append(f"{len(benchmarks)} benchmarks. Budget: `{json.dumps(budget)}`.")
        for dim in ["rlimit", "unrollBound", "terminationWork"]:
            top = sorted(((n[dim], b) for b, n in per_benchmark.items() if dim in n), reverse=True)[:3]
            if top:
                lines.append(f"- most {dim} needed: " + ", ".join(f"{b} ({v:.3g})" for v, b in top))
        if overrides:
            lines.append("- overrides: " + ", ".join(f"{b} `{json.dumps(o)}`" for b, o in overrides.items()))
        if inconclusive:
            lines.append("- inconclusive within the calibration limits (not counted): " +
                         ", ".join(f"{b} ({n})" for b, n in inconclusive))
        if spreads:
            spreads.sort(reverse=True)
            lines.append("- largest spread between the runs: " +
                         ", ".join(f"{b} {dim} ×{s:.2f}" for s, dim, b in spreads[:3]))
        lines.append("")

    os.makedirs(args.out, exist_ok=True)
    for suite, budget in sorted(budgets.items()):
        if not budget["overrides"]:
            del budget["overrides"]
        with open(os.path.join(args.out, f"{suite}.json"), "w") as fh:
            json.dump(budget, fh, indent=2, sort_keys=True)
            fh.write("\n")

    report = "\n".join(lines) + "\n"
    if args.report:
        with open(args.report, "w") as fh:
            fh.write(report)
    else:
        sys.stdout.write(report)


if __name__ == "__main__":
    main()
