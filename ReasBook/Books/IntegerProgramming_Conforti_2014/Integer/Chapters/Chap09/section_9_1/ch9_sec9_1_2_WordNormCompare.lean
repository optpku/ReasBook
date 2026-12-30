/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionRows

/-! Strict comparison of two scaled squared lengths on given rational
vectors. Count the word operations, sign test and final bit inversion.
Expression assembly and host dispatch are outside the count. -/
open scoped Matrix
namespace FlatnessBits.WordNormCompare
open FractionExpr FractionEval FractionRows Polynomial EncodingSize
variable {n : ℕ}

def invert (b : Bool) :=
  FlatnessBits.run [.pop false 4 1 2, .emit true 3, .emit false 3, .halt] [b] 3

theorem flip_spec (b : Bool) : invert b = some ([!b],3) := by
  cases b <;> rfl

def expr (x y : Fin n → ℚ) :=
  Expr.sub (.mul (.lit 4) (dot x x)) (.mul (.lit 3) (dot y y))

def run (x y : Fin n → ℚ) : Option (Bool × ℕ) := do
  let (b,t) ← test (expr x y)
  let (bs,u) ← invert b
  return (bs.headD false,t+u)

theorem execution (x y : Fin n → ℚ) :
    run x y = some (decide (4 * (x ⬝ᵥ x) < 3 * (y ⬝ᵥ y)),steps (expr x y) + 3) := by
  have hb : (!decide (0 ≤ val (expr x y))) = decide (4 * (x ⬝ᵥ x) < 3 * (y ⬝ᵥ y)) := by
    apply Bool.eq_iff_iff.mpr
    simp [expr,val,dot_val,sub_nonneg]
  simp only [run,test_spec,Option.bind_eq_bind,Option.bind_some,flip_spec,hb]
  rfl

theorem equal_case (x y : Fin n → ℚ) (h : 4 * (x ⬝ᵥ x) = 3 * (y ⬝ᵥ y)) :
    run x y = some (false,steps (expr x y) + 3) := by
  simp [execution,h]

theorem weight_bound (x y : Fin n → ℚ) :
    weight (expr x y) ≤ 18 * (rationalVector x + rationalVector y) + 27 := by
  have hn : n ≤ rationalVector x := by
    rw [rationalVector_eq_sum]
    calc
      n = ∑ _ : Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by rw [rational_eq]; omega
  have h4 : EncodingSize.rational 4 = 5 := by decide
  have h3 : EncodingSize.rational 3 = 4 := by decide
  simp only [expr,weight,dot_weight,h4,h3]
  omega

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x y : Fin n → ℚ),
    ∃ t, run x y = some (decide (4 * (x ⬝ᵥ x) < 3 * (y ⬝ᵥ y)),t) ∧
      t ≤ p.eval (EncodingSize.rationalVector x + EncodingSize.rationalVector y) := by
  refine ⟨WordPolynomial.limit (18*X+27) + 3,?_⟩
  intro n x y
  refine ⟨_,execution x y,?_⟩
  simp only [eval_add,eval_ofNat,WordPolynomial.limit_eval,eval_mul,eval_X]
  exact Nat.add_le_add_right ((FractionCost.bound _).trans
    (FractionCost.mono (weight_bound x y))) 3

end FlatnessBits.WordNormCompare
