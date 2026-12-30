/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackEval

/-! Relate the cost returned by the evaluator to the primitive calls.
Every sum or difference duplicates two denominators. The negation in a
difference uses an additional multiplication by the loaded minus one. -/
namespace FlatnessBits.StackLedger
open FractionExpr Binary

def products : Expr → ℕ
  | .lit _ => 0
  | .add x y => products x + products y + 3
  | .sub x y => products x + products y + 4
  | .mul x y => products x + products y + 2

def additions : Expr → ℕ
  | .lit _ => 0
  | .add x y | .sub x y => additions x + additions y + 1
  | .mul x y => additions x + additions y

def extra (w : ℕ) (e : Expr) :=
  products e * (11 * w * w + 17 * w + 6) + additions e * (16 * w + 11)

theorem identity (e : Expr) (w : ℕ) :
    StackEval.charge w e = FractionEval.charge w e + extra w e := by
  induction e with
  | lit x => simp [StackEval.charge, FractionEval.charge, extra, additions, products]
  | add x y hx hy =>
    rw [StackEval.charge, FractionEval.charge, hx, hy, StackEval.sumCost,
      FractionOps.sumCost, StackProduct.overhead, StackEval.additions]
    simp only [extra, products, additions]
    ring
  | sub x y hx hy =>
    rw [StackEval.charge, FractionEval.charge, hx, hy, StackEval.diffCost,
      FractionOps.diffCost, StackProduct.overhead, StackEval.additions]
    simp only [extra, products, additions]
    ring
  | mul x y hx hy =>
    rw [StackEval.charge, FractionEval.charge, hx, hy, StackEval.mulCost,
      FractionOps.mulCost, StackProduct.overhead]
    simp only [extra, products, additions]
    ring

theorem execution (e : Expr) (w : ℕ) (hw : weight e ≤ w) :
    StackEval.eval w e = some (word w (num e), word w (den e),
      FractionEval.charge w e + extra w e) := by
  rw [StackEval.execution e w hw, identity]

theorem restored_volume (e : Expr) (w : ℕ) :
    (products e * (w + 1) + 2 * additions e) * (5 * w + 3) ≤ StackEval.charge w e := by
  rw [identity]
  unfold extra
  ring_nf
  omega

end FlatnessBits.StackLedger
