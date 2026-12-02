#!/usr/bin/env python3
"""Proposes the resource budgets of the test suites from calibration runs.

A calibration run (`-Dcalibrate=<dir>`, see `Budgets.scala` in the integration tests) writes, for each
benchmark of each suite and each solver, what the benchmark needed: the resources of its largest
check and its most unrollings, and, if it runs the termination checker, the lowest termination work
with which its test passed. This script reads one or more such runs, and writes the budget of each
suite to `frontends/benchmarks/budgets`:

- the budget of a suite is a margin over the most that one of its benchmarks needed, apart from
- at most 5 overrides: the benchmarks that need much more than the others, which get their own limits.

The overrides may also tag a benchmark with a solver (`"tags": ["slow"]`), so that the builds can leave
it out by tag (see Budgets.scala). This script keeps the tags of the current budgets, and doesn't add
any: how long a benchmark takes varies with the machine, and leaving one out is a choice about what
the builds test. The report lists the benchmarks that took longer than `--slow` seconds in the
calibration, with every solver, and their tags, as well as the tagged ones that didn't.

The margin on the termination work is a step of the calibration's ladder of termination work: a
benchmark that passed with some work is also expected to pass with twice as much. The test runs with
the budgets check it.

What a benchmark needs with a solver is the most over the configurations of its suite that use that
solver (such as `smt-z3` with and without `--feeling-lucky`), as they share the budget of the solver.
With several runs (such as a second one with `-Dcalibrate-id-shift`, which numbers the identifiers
differently), it is also the most over the runs, and the report shows how much it varies between them
in each configuration (the spread).

    scripts/propose-budgets.py [--margin 2] [--gap 2] [--out frontends/benchmarks/budgets] \
        [--slow 30] [--report report.md] RUN_DIR [RUN_DIR ...]
"""

import argparse
import json
import math
import os
import sys
from collections import defaultdict

MAX_OVERRIDES = 5
MILLION = 1_000_000

# The margin of the termination work over the work with which a benchmark passed: one step of the
# calibration's ladder, see `Calibration.terminationLadder` in Budgets.scala
TERMINATION_MARGIN = 2


def has_rlimit(solver):
    return solver in ("smt-cvc4", "smt-cvc5") or "z3" in solver


def load_runs(dirs):
    """{(suite, solver): {benchmark: [usage of each run and configuration of the suite with solver]}}"""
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


def needs(u, margins=(1.0, 1.0, 1.0)):
    """What the benchmark of usage `u` needs, in the units of the budget: the rlimit in millions, the
    unroll bound, and the termination work. With `margins`, the margins of the resources, of the
    unrollings and of the termination work are included."""
    margin, unroll_margin, termination_margin = margins
    n = {}
    if u.get("resources") is not None:
        n["rlimit"] = u["resources"] / MILLION * margin
    if u.get("unrollings") is not None:
        n["unrollBound"] = u["unrollings"] * unroll_margin
    if u.get("terminationWork") is not None:
        n["terminationWork"] = u["terminationWork"] * termination_margin
    return n


def limit(dim, need):
    """The limit of `need`, which includes its margin."""
    if dim in ("rlimit", "unrollBound"):
        return max(1, math.ceil(need))
    return need


def gaps(ranked, gap):
    """The numbers of benchmarks at the top of `ranked` (needs in decreasing order) that need at least
    `gap` times more than all the others, up to MAX_OVERRIDES, in increasing order, starting with 0."""
    ks = [0]
    for j in range(1, min(MAX_OVERRIDES, len(ranked) - 1) + 1):
        if ranked[j][1] > 0 and ranked[j - 1][1] >= gap * ranked[j][1]:
            ks.append(j)
    return ks


DIMS = ["rlimit", "unrollBound", "terminationWork"]


def propose(per_solver, gap):
    """The budget of each solver of a suite and the overrides of the suite, from what each benchmark
    needs with each solver: {solver: {benchmark: {dim: need}}}. The overrides are at most
    MAX_OVERRIDES benchmarks, over all the solvers."""
    ranked = {}
    for solver, per_benchmark in per_solver.items():
        for dim in DIMS:
            r = sorted(((b, n[dim]) for b, n in per_benchmark.items() if dim in n),
                       key=lambda bn: (-bn[1], bn[0]))
            if r:
                ranked[(solver, dim)] = r
    candidates = {key: gaps(r, gap) for key, r in ranked.items()}
    ks = {key: c[-1] for key, c in candidates.items()}

    def overridden():
        return {b for key, k in ks.items() for b, _ in ranked[key][:k]}

    # At most MAX_OVERRIDES benchmarks: give up the outliers whose limit then raises the budget the
    # least, relative to the budget without them
    while len(overridden()) > MAX_OVERRIDES:
        def cost(key):
            r, k = ranked[key], ks[key]
            fewer = max(c for c in candidates[key] if c < k)
            return (r[fewer][1] / r[k][1], key)
        key = min((key for key in ks if ks[key] > 0), key=cost)
        ks[key] = max(c for c in candidates[key] if c < ks[key])

    budgets = {solver: {} for solver in per_solver}
    for (solver, dim), r in ranked.items():
        budgets[solver][dim] = limit(dim, r[ks[(solver, dim)]][1])
    overrides = {}
    for (solver, dim), r in sorted(ranked.items()):
        for b, need in r[:ks[(solver, dim)]]:
            needed = limit(dim, need)
            if needed > budgets[solver][dim]:
                overrides.setdefault(b, {}).setdefault(solver, {})[dim] = needed
    return budgets, overrides


def spread(runs, solver):
    """For each dimension, how much more the run that needed the most needed than the one that needed
    the least, in the same configuration of the suite."""
    s = {}
    configurations = defaultdict(list)
    for u in runs:
        configurations[u.get("configuration")].append(needs(u))
    for all_needs in configurations.values():
        for dim in DIMS:
            values = [n[dim] for n in all_needs if dim in n]
            if len(values) > 1 and min(values) > 0:
                s[dim] = max(s.get(dim, 1.0), max(values) / min(values))
    return s


def tags_of(path):
    """The tags of each (benchmark, solver) pair that the budget at `path` tags."""
    if not os.path.exists(path):
        return {}
    with open(path) as fh:
        overrides = json.load(fh).get("overrides", {})
    return {(b, solver): limits["tags"] for b, by_solver in overrides.items()
            for solver, limits in by_solver.items() if limits.get("tags")}


def slow_report(usages, out, threshold):
    """The report of the slow benchmarks of each suite, with every solver."""
    lines = ["## Slow benchmarks", "",
             f"The benchmarks that took more than {threshold:g} s in the calibration, and those that the budgets "
             "tag (`\"tags\"` in their overrides), which the builds can leave out by tag.", ""]
    for suite in sorted({suite for suite, _ in usages}):
        tagged = tags_of(os.path.join(out, f"{suite}.json"))
        seconds = {(b, solver): max(u.get("seconds", 0) for u in runs)
                   for (s, solver), benchmarks in usages.items() if s == suite
                   for b, runs in benchmarks.items()}
        slow = sorted(((t, b, solver) for (b, solver), t in seconds.items() if t > threshold), reverse=True)
        stale = sorted((b, solver) for b, solver in tagged if seconds.get((b, solver), 0) <= threshold)
        if not slow and not stale:
            continue
        lines.append(f"### {suite}")
        lines.append("")
        for t, b, solver in slow:
            mark = "tagged " + ", ".join(tagged[(b, solver)]) if (b, solver) in tagged else "**not tagged**"
            lines.append(f"- {b} with {solver}: {t:.0f} s, {mark}")
        for b, solver in stale:
            t = seconds.get((b, solver))
            took = f"{t:.0f} s" if t is not None else "not in the calibration"
            lines.append(f"- {b} with {solver}: tagged {', '.join(tagged[(b, solver)])}, {took}")
        lines.append("")
    return lines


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
    ap.add_argument("--slow", type=float, default=30.0,
                    help="how many seconds a benchmark takes in the calibration for the report to list it as slow")
    ap.add_argument("--report", help="where to write the report (Markdown), instead of the standard output")
    args = ap.parse_args()

    usages = load_runs(args.runs)
    if not usages:
        sys.exit(f"No calibration results in {', '.join(args.runs)}")

    budgets = {}
    lines = ["# Proposed budgets", "",
             f"Runs: {len(args.runs)}, margin {args.margin} on the resources and {args.unroll_margin} on the "
             f"unrollings, {TERMINATION_MARGIN} on the termination work, gap for an override {args.gap}. "
             "The needs below include the margins.", ""]

    suites = defaultdict(dict)
    for (suite, solver), benchmarks in usages.items():
        if has_rlimit(solver):
            suites[suite][solver] = benchmarks

    for suite, per_solver_runs in sorted(suites.items()):
        per_solver = {}
        details = {}
        for solver, benchmarks in sorted(per_solver_runs.items()):
            per_benchmark = {}
            inconclusive = []
            spreads = []
            for b, runs in sorted(benchmarks.items()):
                merged = {}
                for u in runs:
                    for dim, v in needs(u, (args.margin, args.unroll_margin, TERMINATION_MARGIN)).items():
                        merged[dim] = max(v, merged.get(dim, v))
                per_benchmark[b] = merged
                if any(u["inconclusive"] > 0 for u in runs):
                    inconclusive.append((b, max(u["inconclusive"] for u in runs)))
                for dim, sp in spread(runs, solver).items():
                    spreads.append((sp, dim, b))
            per_solver[solver] = per_benchmark
            slowest = sorted(((max(u.get("seconds", 0) for u in runs), b) for b, runs in benchmarks.items()),
                             reverse=True)[:5]
            details[solver] = (len(benchmarks), inconclusive, spreads, slowest)

        solver_budgets, overrides = propose(per_solver, args.gap)
        budgets[suite] = {"budgets": solver_budgets, "overrides": overrides}

        lines.append(f"## {suite}")
        lines.append("")
        if overrides:
            lines.append(f"Overrides ({len(overrides)}): " +
                         ", ".join(f"{b} `{json.dumps(o)}`" for b, o in sorted(overrides.items())))
            lines.append("")
        for solver, per_benchmark in sorted(per_solver.items()):
            count, inconclusive, spreads, slowest = details[solver]
            lines.append(f"### {solver}")
            lines.append("")
            lines.append(f"{count} benchmarks. Budget: `{json.dumps(solver_budgets[solver])}`.")
            for dim in DIMS:
                top = sorted(((n[dim], b) for b, n in per_benchmark.items() if dim in n), reverse=True)[:3]
                if top:
                    lines.append(f"- most {dim} needed: " + ", ".join(f"{b} ({v:.3g})" for v, b in top))
            if slowest and slowest[0][0] > 0:
                lines.append("- slowest in the calibration: " + ", ".join(f"{b} ({t:.0f} s)" for t, b in slowest))
            if inconclusive:
                lines.append("- inconclusive within the calibration limits (not counted): " +
                             ", ".join(f"{b} ({n})" for b, n in inconclusive))
            if spreads:
                spreads.sort(reverse=True)
                lines.append("- largest spread between the runs: " +
                             ", ".join(f"{b} {dim} ×{sp:.2f}" for sp, dim, b in spreads[:3]))
            lines.append("")

    # Before the budgets are written, with the tags that they keep
    lines.extend(slow_report(usages, args.out, args.slow))

    os.makedirs(args.out, exist_ok=True)
    for suite, budget in sorted(budgets.items()):
        if not budget["overrides"]:
            del budget["overrides"]
        # Keep the tags of the current budget, which a calibration doesn't propose
        path = os.path.join(args.out, f"{suite}.json")
        for (b, solver), tags in sorted(tags_of(path).items()):
            budget.setdefault("overrides", {}).setdefault(b, {}).setdefault(solver, {})["tags"] = tags
        with open(path, "w") as fh:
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
