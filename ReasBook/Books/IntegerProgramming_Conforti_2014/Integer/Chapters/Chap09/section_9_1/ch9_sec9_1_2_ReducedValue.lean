/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordRatio
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionValue

/-! Feed the unreduced numerator and denominator directly to the word
normalizer. The fit proof is erased. The subtotal includes expression
arithmetic and reduction, excluding host control and final decoding. -/
namespace FlatnessBits.ReducedValue
open FractionExpr Polynomial

def Good (t : Option FractionOps.Pair) : Prop :=
  ∀ x y c, t = some (x, y, c) → WordRatio.Fits x y

theorem invariant (e : Expr) : Good (FractionEval.eval (weight e) e) := by
  rw [FractionEval.execution e _ le_rfl]
  intro x y c h
  cases h
  exact ⟨weight e, num e, den e, rfl, rfl, fits e⟩

def finish (t : Option FractionOps.Pair) (h : Good t) : Option (ℚ × ℕ) :=
  match t with
  | none => none
  | some (x, y, c) => do
    let (q, r) ← WordRatio.run x y (h x y c rfl)
    return (q, c + r)

def eval (e : Expr) : Option (ℚ × ℕ) :=
  finish (FractionEval.eval (weight e) e) (invariant e)

def cost (e : Expr) : ℕ :=
  FractionEval.charge (weight e) e + WordRatio.charge (weight e) (num e) (den e)

theorem execution (e : Expr) : eval e = some (val e, cost e) := by
  suffices ∀ h : Good (FractionEval.eval (weight e) e), finish _ h = some (val e, cost e)
    from this (invariant e)
  rw [FractionEval.execution e _ le_rfl]
  intro h
  rw [finish, WordRatio.execution _ _ _ (fits e).1 (fits e).2, value]
  rfl

noncomputable def limit : Polynomial ℕ :=
  (12 * X^4 + 39 * X^3 + 41 * X^2 + 14 * X + 3) + WordRatio.limit

theorem bound (e : Expr) : cost e ≤ limit.eval (weight e) := by
  simp only [limit, eval_add, eval_mul, eval_X, eval_pow, eval_ofNat]
  exact Nat.add_le_add (FractionValue.bound e) (WordRatio.bound _ _ _ (fits e).2)

end FlatnessBits.ReducedValue
