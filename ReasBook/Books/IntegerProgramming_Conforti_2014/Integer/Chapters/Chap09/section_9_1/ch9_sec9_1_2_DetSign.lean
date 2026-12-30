/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionCost

/-! Nonzero testing by two signed rational expression evaluations. Both
evaluations are executed and their returned instruction counts are added. -/
namespace FlatnessBits.DetSign
open FractionExpr

def test (e : Expr) : Option (Bool × ℕ) := do
  let (p, t) ← FractionEval.test e
  let (q, u) ← FractionEval.test (.sub (.lit 0) e)
  return (!(p && q), t + u)

def subtotal (e : Expr) : ℕ :=
  FractionEval.steps e + FractionEval.steps (.sub (.lit 0) e)

theorem execution (e : Expr) :
    test e = some (decide (val e ≠ 0), subtotal e) := by
  rw [test, FractionEval.test_spec, FractionEval.test_spec]
  rcases lt_trichotomy (val e) 0 with h | h | h
  · simp [subtotal, val, h.not_ge, h.ne]
  · simp [subtotal, val, h]
  · simp [subtotal, val, h.not_ge, h.ne']

theorem bound (e : Expr) : subtotal e ≤ 2 * FractionCost.limit (weight e + 6) := by
  have w : weight (.sub (.lit 0) e) = weight e + 6 := by
    rw [weight, weight, show EncodingSize.rational 0 = 2 by rfl]
    omega
  rw [subtotal, two_mul, ← w]
  exact Nat.add_le_add
    ((FractionCost.bound e).trans (FractionCost.mono (by rw [w]; omega)))
    (FractionCost.bound _)

end FlatnessBits.DetSign
