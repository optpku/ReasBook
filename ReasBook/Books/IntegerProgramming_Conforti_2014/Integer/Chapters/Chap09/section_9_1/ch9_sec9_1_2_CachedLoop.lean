/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetSearch

/-! The input domain has already been checked at entry to the search.
The candidate test can omit the repeated projections for boundedness.
The equality below includes rejected candidates and arithmetic receipts. -/

namespace FlatnessBits.CachedLoop
open RationalGrid RoundingSearch FlatnessGeometry

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Evaluate a candidate under the precondition that the input is bounded. -/
def test (p : Data n) : Option (Bool × ℕ) := do
  let (unit,t) ← DetSign.test (DetExpr.expr p.1)
  if !unit then return (false,t)
  let (inner,u) ← FractionCost.run (DetInner.rows A b (innerMatrix p.1) p.2)
  if !inner then return (false,t+u)
  let (outer,v) ← DetOuter.test A b p.1 p.2
  return (outer,t+u+v)

theorem total (p : Data n) : (test A b p).isSome = true := by
  simp only [test, DetSign.execution, FractionCost.execution, DetOuter.execution,
    Option.bind_eq_bind, Option.bind_some]
  split <;> first | rfl | split <;> rfl

def inspect (p : Data n) : Bool × ℕ :=
  (test A b p).get (total A b p)

def scan : List (Data n) → (Option (Data n) × ℕ) × ℕ
  | [] => ((none, 0), 0)
  | p :: ps =>
    let (ok,t) := inspect A b p
    if ok then ((some p, 1), t) else
      let ((r,c),u) := scan ps
      ((r,c+1),t+u)

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))

include hi hk in
theorem inspect_eq (p : Data n) : inspect A b p = DetSearch.inspect A b p := by
  have hb := BoundedTest.complete A b (hi.mono interior_subset) hk
  have he : test A b p = DetSandwich.test A b p.1 p.2 := by
    simp only [test, DetSandwich.test, DetSandwich.innerRows, hb,
      Bool.not_true, Bool.false_eq_true, if_false, pure_bind]
  unfold inspect DetSearch.inspect
  simp only [he]

include hi hk in
theorem scan_eq (xs : List (Data n)) : scan A b xs = DetSearch.scan A b xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih => rw [scan, DetSearch.scan, inspect_eq A b hi hk, ih]

include hi hk in
private theorem advance (k : ℕ) (h : k ≤ level A b hi hk)
    (he : (scan A b (grid n k)).1.1 = none) : k + 1 ≤ level A b hi hk := by
  apply RoundingLoop.advance A b hi hk h
  rwa [← DetSearch.scan_eq, ← scan_eq A b hi hk]

def loop (k : ℕ) (h : k ≤ level A b hi hk) : (Data n × ℕ) × ℕ :=
  match he : scan A b (grid n k) with
  | ((some p,c),t) => ((p,c),t)
  | ((none,c),t) =>
    let z := loop (k+1) (advance A b hi hk k h (by rw [he]))
    ((z.1.1,c+z.1.2),t+z.2)
termination_by level A b hi hk - k
decreasing_by
  have := advance A b hi hk k h (by rw [he])
  omega

theorem loop_eq (k : ℕ) (h : k ≤ level A b hi hk) :
    loop A b hi hk k h = DetSearch.loop A b hi hk k h := by
  have hs := scan_eq A b hi hk (grid n k)
  rw [loop, DetSearch.loop]
  split <;> rename_i he <;> rw [he] at hs
  · split <;> rename_i hf <;> rw [hf] at hs
    · simpa using hs
    · simp at hs
  · have hl := advance A b hi hk k h (by rw [he])
    split <;> rename_i hf <;> rw [hf] at hs
    · simp at hs
    · rw [loop_eq (k+1) hl, (Prod.mk.inj (Prod.mk.inj hs).1).2, (Prod.mk.inj hs).2]
termination_by level A b hi hk - k

end FlatnessBits.CachedLoop
