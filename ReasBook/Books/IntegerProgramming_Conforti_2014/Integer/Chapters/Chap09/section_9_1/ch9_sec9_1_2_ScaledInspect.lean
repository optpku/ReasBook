/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CachedLoop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordScale

/-! Inspect one candidate after the domain check. A nonsingular candidate
runs the word scaling exactly once. Keep its computed matrix on success. -/

namespace FlatnessBits.ScaledInspect
open RationalGrid RoundingSearch FlatnessGeometry

variable {m n : ℕ}

def scaled (p : Data n) : Data n := (innerMatrix p.1, p.2)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def test (p : Data n) : Option (Option (Data n) × ℕ) := do
  let (unit,t) ← DetSign.test (DetExpr.expr p.1)
  if !unit then return (none,t)
  let (D,s) ← WordScale.run p.1
  let (inner,u) ← FractionCost.run (DetInner.rows A b D p.2)
  if !inner then return (none,t+u+s)
  let (outer,v) ← DetOuter.test A b p.1 p.2
  return ((if outer then some (D,p.2) else none),t+u+v+s)

theorem total (p : Data n) : (test A b p).isSome = true := by
  simp only [test, DetSign.execution, WordScale.execution, FractionCost.execution,
    DetOuter.execution, Option.bind_eq_bind, Option.bind_some]
  split <;> first | rfl | split <;> rfl

def inspect (p : Data n) : Option (Data n) × ℕ :=
  (test A b p).get (total A b p)

private theorem test_eq (p : Data n) :
    test A b p = (CachedLoop.test A b p).map (fun r ↦
      ((if r.1 then some (scaled p) else none),
        r.2 + (if p.1.det ≠ 0 then WordScale.cost p.1 else 0))) := by
  by_cases h : p.1.det ≠ 0
  · simp only [test, CachedLoop.test, DetSign.execution, DetExpr.expr_val, decide_eq_true h,
      if_pos h, Bool.not_true, Bool.false_eq_true, if_false, WordScale.execution,
      FractionCost.execution, DetOuter.execution, Option.bind_eq_bind, Option.bind_some,
      pure_bind, scaled]
    split <;> rfl
  · simp [test, CachedLoop.test, DetSign.execution, DetExpr.expr_val, h]

theorem inspect_spec (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) (p : Data n) :
    inspect A b p = ((if accept A b p then some (scaled p) else none),
      DetSandwich.subtotal A b p.1 p.2 + (if p.1.det ≠ 0 then WordScale.cost p.1 else 0)) := by
  have he : CachedLoop.test A b p =
      some (accept A b p, DetSandwich.subtotal A b p.1 p.2) := by
    rw [← DetSearch.inspect_spec A b p, ← CachedLoop.inspect_eq A b hi hk p]
    exact (Option.some_get (CachedLoop.total A b p)).symm
  apply Option.get_of_eq_some
  rw [test_eq, he]
  rfl

end FlatnessBits.ScaledInspect
