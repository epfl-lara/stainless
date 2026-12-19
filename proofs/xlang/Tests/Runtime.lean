import XLang
open XLang XLang.Runtime

def executeExpr (s : String) (depth := 100) : Except Signal Value := do
  let .ok e := SExpr.parse s | throw (.unsupported "syntax")
  return ← ((eval {} depth [] e).run #[]).1

def gives (s : String) (v : Value) := (executeExpr s).toOption == some v

#guard gives "(apply (lambda ((val x (Int) ())) (+ (var x (Int) ()) (int 2))) ((int 3)))" (.int 5)
#guard gives "(tuple-select (tuple ((int 1) (int 9))) 2)" (.int 9)
#guard gives "(match (adt Pair () ((int 7))) ((match-case (adt-pattern () Pair () ((wildcard-pattern ((val x (Int) ()))))) () (var x (Int) ()))))" (.int 7)
#guard gives "(element-of-set (int 4) (finite-set ((int 4) (int 1)) (Int)))" (.bool true)
#guard gives "(multiplicity-in-bag (int 1) (finite-bag (((int 1) (int 3))) (Int)))" (.int 3)
#guard gives "(map-apply (finite-map (((int 2) (int 9))) (int 7) (Int) (Int)) (int 2))" (.int 9)
#guard gives "(array-select (array-updated (finite-array ((int 5)) (Int)) (bv true #b0 32) (int 7)) (bv true #b0 32))" (.int 7)
#guard gives "(and ((bool false) (jvm-div (int 1) (int 0))))" (.bool false)
#guard gives "(neg (bv true #b1 32))" (int32 (-1))
#guard (executeExpr "(choose (val x (Int) ()) (bool true))").toOption.isNone
#guard (match read (include_str "Sum.xlang") with
  | .ok p => ((Runtime.execute p "testSum" [] 100).toOption.bind (·.1.toOption)) == some (.int 15)
  | _ => false)

#guard gives "(let-var (val x (Int) ()) (int 3) (block ((assign (var x (Int) ()) (int 6))) (var x (Int) ())))" (.int 6)
#guard gives "(let (val a (array-type (Int)) ()) (finite-array ((int 2)) (Int)) (let (val b (array-type (Int)) ()) (var a (array-type (Int)) ()) (block ((array-update (var b (array-type (Int)) ()) (bv true #b0 32) (int 7))) (array-select (var a (array-type (Int)) ()) (bv true #b0 32)))))" (.int 7)
#guard (match executeExpr "(while (bool true) (unit-literal) () () ())" 5 with
  | .error .exhausted => true
  | _ => false)
#guard (match executeExpr "(while (bool false) (unit-literal) ((bool false)) () ())" with
  | .error (.stuck _) => true
  | _ => false)
#guard (match executeExpr "(block ((return (int 4))) (int 5))" with
  | .error (.returned (.int 4)) => true
  | _ => false)

#guard gives "(try (throw (int 3)) ((match-case (wildcard-pattern ()) () (int 5))) ())" (.int 5)
#guard (match executeExpr "(try (throw (int 3)) () ((throw (int 4))))" with
  | .error (.thrown (.int 4)) => true
  | _ => false)
#guard (match executeExpr "(try (jvm-div (int 3) (int 0)) ((match-case (wildcard-pattern ()) () (int 5))) ())" with
  | .error (.stuck _) => true
  | _ => false)
