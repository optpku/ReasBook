/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackOuter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackScale

namespace FlatnessBits.StackScan
open RationalGrid ReductionBudget
open ReducedSearch (replaceCost)

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def test (p : Data n) : Option (Option (Data n) × ℕ) := do
  let (unit, t) ← StackSign.test (DetExpr.expr p.1)
  if !unit then return (none, t)
  let (D, s) ← StackScale.run p.1
  let (inner, u) ← StackEval.all (DetInner.rows A b D p.2)
  if !inner then return (none, t + u + s)
  let (outer, v) ← StackOuter.test A b p.1 p.2
  return ((if outer then some (D, p.2) else none), t + u + v + s)

theorem test_total (p : Data n) : (test A b p).isSome = true := by
  simp only [test, StackSign.execution, StackScale.execution, StackEval.all_spec,
    StackOuter.execution, Option.bind_eq_bind, Option.bind_some]
  split <;> first | rfl | split <;> rfl

def inspect (p : Data n) : Option (Data n) × ℕ :=
  (test A b p).get (test_total A b p)

theorem single (p : Data n) :
    (inspect A b p).1 = (ReducedScan.inspect A b p).1 ∧
      StackFrames.Compared (ReducedScan.inspect A b p).2 (inspect A b p).2 := by
  obtain ⟨l, u⟩ := StackSign.comparison (DetExpr.expr p.1)
  obtain ⟨ls, us⟩ := StackScale.comparison p.1
  have hi := StackEval.sums (f := FractionEval.steps) (g := StackEval.steps)
    (fun e ↦ (StackEval.stages e).2) (DetInner.rows A b (FlatnessGeometry.innerMatrix p.1) p.2)
  obtain ⟨lo, uo⟩ := StackOuter.comparison A b p.1 p.2
  simp only [inspect, ReducedScan.inspect, test, ReducedScan.test, DetSign.execution,
    StackSign.execution, StackScale.execution, ReducedScale.execution,
    StackEval.all_spec, FractionCost.execution, StackOuter.execution, DetOuter.execution,
    Option.bind_eq_bind, Option.bind_some]
  split
  · exact ⟨rfl, l, u⟩
  · split <;> simp only [Option.pure_def, Option.bind_some, Option.get_some, true_and,
      StackFrames.Compared] <;> omega

def scan : List (Data n) → (Option (Data n) × ℕ) × ℕ
  | [] => ((none, 0), 0)
  | p :: ps =>
    let (ans, t) := inspect A b p
    match ans with
    | some q => ((some q, 1), t)
    | none =>
      let ((r, c), u) := scan ps
      ((r, c + 1), t + u)

theorem simulate (xs : List (Data n)) :
    (scan A b xs).1 = (ReducedScan.scan A b xs).1 ∧
    StackFrames.Compared (ReducedScan.scan A b xs).2 (scan A b xs).2 := by
  induction xs with
  | nil => exact ⟨rfl, le_rfl, le_rfl⟩
  | cons p ps ih =>
    obtain ⟨hr, hl, hu⟩ := single A b p
    cases h : (ReducedScan.inspect A b p).1 with
    | some q =>
      simp only [scan, ReducedScan.scan, hr, h]
      exact ⟨True.intro, hl, hu⟩
    | none =>
      obtain ⟨he, lo, hi⟩ := ih
      simp only [scan, ReducedScan.scan, hr, h, he, StackFrames.Compared]
      exact ⟨True.intro, by omega, by omega⟩

end FlatnessBits.StackScan
