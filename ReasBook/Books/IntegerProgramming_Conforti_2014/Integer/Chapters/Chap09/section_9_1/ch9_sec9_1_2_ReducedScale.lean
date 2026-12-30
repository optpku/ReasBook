/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedSearch

/-! Scale each nonsingular candidate by reduced word arithmetic. Preserve
the earlier stopping point and compare instruction totals for the prefix
actually visited. Host traversal, decoding and control are excluded. -/

namespace FlatnessBits.ReducedScale
open FlatnessGeometry Columns ReductionBudget
variable {n : ℕ} (C : Shape n)

def cost := ∑ i, ∑ j, ReducedValue.cost (WordScale.entry C i j)

def run : Option (Shape n × ℕ) := do
  let (rows, t) ← FractionValue.tabulate n fun i ↦
    FractionValue.tabulate n fun j ↦ ReducedValue.eval (WordScale.entry C i j)
  return (Matrix.of rows, t)

theorem execution : run C = some (innerMatrix C, cost C) := by
  have hr (i : Fin n) := FractionValue.tabulate_spec n
    (fun j ↦ ReducedValue.eval (WordScale.entry C i j)) ((innerMatrix C) i)
    (fun j ↦ ReducedValue.cost (WordScale.entry C i j))
    (fun j ↦ ReducedValue.execution (WordScale.entry C i j))
  rw [run, FractionValue.tabulate_spec n _ (fun i ↦ innerMatrix C i)
    (fun i ↦ ∑ j, ReducedValue.cost (WordScale.entry C i j)) hr]
  rfl

theorem covers : Covers (cost C) (WordScale.cost C) :=
  total fun i ↦ total fun j ↦ scalar (WordScale.entry C i j)

end FlatnessBits.ReducedScale

namespace FlatnessBits.ReducedScan
open RationalGrid ReductionBudget
open ReducedSearch (replaceCost)

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def test (p : Data n) : Option (Option (Data n) × ℕ) := do
  let (unit, t) ← DetSign.test (DetExpr.expr p.1)
  if !unit then return (none, t)
  let (D, s) ← ReducedScale.run p.1
  let (inner, u) ← FractionCost.run (DetInner.rows A b D p.2)
  if !inner then return (none, t + u + s)
  let (outer, v) ← DetOuter.test A b p.1 p.2
  return ((if outer then some (D, p.2) else none), t + u + v + s)

theorem test_total (p : Data n) : (test A b p).isSome = true := by
  simp only [test, DetSign.execution, ReducedScale.execution, FractionCost.execution,
    DetOuter.execution, Option.bind_eq_bind, Option.bind_some]
  split <;> first | rfl | split <;> rfl

def inspect (p : Data n) : Option (Data n) × ℕ :=
  (test A b p).get (test_total A b p)

theorem inspect_simulate (p : Data n) :
    (inspect A b p).1 = (ScaledInspect.inspect A b p).1 ∧
    Covers (inspect A b p).2 (ScaledInspect.inspect A b p).2 := by
  simp only [inspect, ScaledInspect.inspect, test, ScaledInspect.test, DetSign.execution,
    ReducedScale.execution, WordScale.execution, FractionCost.execution, DetOuter.execution,
    Option.bind_eq_bind, Option.bind_some]
  split
  · exact ⟨rfl, replaceCost _⟩
  · split <;> simp only [Option.pure_def, Option.bind_some, Option.get_some, true_and] <;>
      exact plus (replaceCost _) (ReducedScale.covers p.1)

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
    (scan A b xs).1 = (ScaledScan.scan A b xs).1 ∧
    Covers (scan A b xs).2 (ScaledScan.scan A b xs).2 := by
  induction xs with
  | nil => exact ⟨rfl, replaceCost 0⟩
  | cons p ps ih =>
    obtain ⟨hr, ht⟩ := inspect_simulate A b p
    cases h : (ScaledInspect.inspect A b p).1 with
    | some q =>
      simp only [scan, ScaledScan.scan, hr, h]
      exact ⟨True.intro, ht⟩
    | none =>
      simp only [scan, ScaledScan.scan, hr, h, ih.1]
      exact ⟨True.intro, plus ht ih.2⟩

end FlatnessBits.ReducedScan
