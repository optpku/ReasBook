/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalOrthogonal
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordProjection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordOrthogonalStep
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordNormCompare

/-! Unconditional bounds for word calls on rational vectors.
The coefficient follows Lean's total division convention at zero. -/
namespace FlatnessBits.WordVectorLimit
open FractionRows EncodingSize Polynomial Conforti96.RationalOrthogonal
open scoped Matrix

theorem projection : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x y : Fin n → ℚ),
    WordOrthogonalRatio.cost x y + EncodingSize.rational (ratio x y) ≤
      p.eval (rationalVector x + rationalVector y) := by
  obtain ⟨p,hp⟩ := ReducedQuotient.polynomial
  let w : Polynomial ℕ := 4 + 10*X
  refine ⟨2 * ReducedValue.limit.comp w + p.comp (2*w) + (4*(2*w) + 3),?_⟩
  intro n x y
  let s := rationalVector x + rationalVector y
  have hn := vector_size_ge y
  have hd (a : Fin n → ℚ) (ha : rationalVector a ≤ s) :
      ReducedValue.cost (dot a y) ≤ ReducedValue.limit.eval (4 + 10*s) ∧
      EncodingSize.rational (a ⬝ᵥ y) ≤ 2 * (4 + 10*s) := by
    have hw : FractionExpr.weight (dot a y) ≤ 4 + 10*s := by
      rw [dot_weight]
      unfold s at *
      omega
    rw [← dot_val]
    exact ⟨(ReducedValue.bound _).trans (evalMono _ hw),
      (VertexLength.reduced_size _).trans (Nat.mul_le_mul_left _ hw)⟩
  obtain ⟨ha,hu⟩ := hd x (Nat.le_add_right _ _)
  obtain ⟨hb,hv⟩ := hd y (Nat.le_add_left _ _)
  simp only [WordOrthogonalRatio.cost,ratio,w,eval_add,eval_mul,eval_comp,eval_ofNat,eval_X]
  rw [two_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) (hp _ _ _ hu hv))
    (WordQuotient.size _ _ _ hu hv)

theorem step : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x y : Fin n → ℚ) (q : ℚ),
    WordOrthogonalStep.cost x y q + rationalVector (x - q • y) ≤
      p.eval (rationalVector x + rationalVector y + EncodingSize.rational q) :=
  ⟨WordOrthogonalStep.envelope, fun x y q ↦ WordOrthogonalStep.bound x y q⟩

theorem compare : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x y : Fin n → ℚ),
    FractionEval.steps (WordNormCompare.expr x y) + 3 ≤
      p.eval (rationalVector x + rationalVector y) := by
  obtain ⟨p,hp⟩ := WordNormCompare.certified
  refine ⟨p,?_⟩
  intro n x y
  obtain ⟨t,ht,hb⟩ := hp x y
  rw [WordNormCompare.execution] at ht
  cases ht
  exact hb

end FlatnessBits.WordVectorLimit
