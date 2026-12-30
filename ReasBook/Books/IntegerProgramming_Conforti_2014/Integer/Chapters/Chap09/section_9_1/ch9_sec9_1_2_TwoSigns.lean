/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoundedTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSize

/-! Test the signs of all coefficients of a one-dimensional system.
Both scans run every expression through FractionEval.test. The count sums
their machine steps and excludes list construction and Boolean control. -/

namespace FlatnessBits.TwoSigns
open FractionExpr
variable (s : Projection.System 1)

private def direct := List.ofFn fun i ↦ Expr.lit (s.A i 0)
private def negated := List.ofFn fun i ↦ Expr.sub (.lit 0) (.lit (s.A i 0))

/-- A negative coefficient violates the first scan and a positive coefficient
violates the second. Zero coefficients violate neither scan. -/
def test : Option (Bool × ℕ) := do
  let (allNonneg,t) ← FractionCost.run (direct s)
  let (allNonpos,u) ← FractionCost.run (negated s)
  return (!allNonneg && !allNonpos, t+u)

def cost : ℕ :=
  ((direct s).map FractionEval.steps).sum + ((negated s).map FractionEval.steps).sum

theorem execution : test s = some (BoundedTest.twoSided s, cost s) := by
  simp only [test, FractionCost.execution, Option.pure_def, Option.bind_eq_bind, Option.bind_some, cost,
    Option.some.injEq, Prod.mk.injEq, and_true]
  apply Bool.eq_iff_iff.mpr
  simp [direct,negated,List.all_eq_false,val,BoundedTest.twoSided,
    Interval.lowers,Interval.uppers,Finset.filter_nonempty_iff]

theorem bound (k : ℕ) (h : Projection.Fits s k) :
    cost s ≤ s.m * (2 * FractionCost.limit (k + 8)) := by
  have hd := FractionCost.sum_bound (direct s) (k + 8) (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    have := h.1 i 0
    simp only [weight]
    omega)
  have hn := FractionCost.sum_bound (negated s) (k + 8) (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    have := h.1 i 0
    simp only [weight,show EncodingSize.rational 0 = 2 by decide]
    omega)
  simpa only [cost,direct,negated,List.length_ofFn,two_mul,mul_add] using Nat.add_le_add hd hn

end FlatnessBits.TwoSigns
