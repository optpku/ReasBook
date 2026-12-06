/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Selection
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.FactorFamily
public import Mathlib.Data.ENNReal.Inv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ANTLocal.Ch20.EqualDegreeOutput

open ANTLocal.Ch20 Polynomial
open scoped Classical BigOperators ENNReal

/-- Expectations of finite PMF pushforwards can be computed in their original
sample space. The values may be extended nonnegative reals. -/
theorem sum_weighted_map {A B : Type*} [Fintype A] [Fintype B]
    (μ : PMF A) (f : A → B) (cost : B → ℝ≥0∞) :
    (∑ b, μ.map f b * cost b) = ∑ a, μ a * cost (f a) := by
  classical
  simp only [PMF.map_apply, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul]
  simp

def trueCount {n : ℕ} (mask : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => mask i = true)).card

def falseCount {n : ℕ} (mask : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => ¬ mask i = true)).card

theorem countMask_eq {n : ℕ} (mask : Fin n → Bool) :
    (trueCount mask : ℚ) = maskCount mask := by
  unfold trueCount maskCount
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases h : mask i <;> simp [h]

theorem countMask_compl {n : ℕ} (mask : Fin n → Bool) :
    trueCount mask + falseCount mask = n := by
  simpa [trueCount,falseCount] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => mask i = true)

def maskDegreeWeight {n : ℕ} (k : ℕ) (mask : Fin n → Bool) : ℕ :=
  (k * trueCount mask)^2 + (k * falseCount mask)^2

private theorem maskDegreeWeight_rat {n : ℕ} (k : ℕ) (mask : Fin n → Bool) :
    (maskDegreeWeight k mask : ℚ) =
      (((k : ℚ) * maskCount mask)^2 + ((k : ℚ) * ((n : ℚ) - maskCount mask))^2) := by
  have hs : (falseCount mask : ℚ) = (n : ℚ) - maskCount mask := by
    have hx : (trueCount mask : ℚ) + (falseCount mask : ℚ) = (n : ℚ) := by
      exact_mod_cast countMask_compl mask
    rw [countMask_eq] at hx
    linarith
  rw [maskDegreeWeight, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
    countMask_eq, hs]

theorem uniformMask_degree_weight {n : ℕ} (k : ℕ) (two : 2 ≤ n) :
    (∑ mask : Fin n → Bool, PMF.uniformOfFintype (Fin n → Bool) mask *
      (maskDegreeWeight k mask : ℝ≥0∞)) ≤
        (3/4 : ℝ≥0∞) * ((k*n : ℕ) : ℝ≥0∞)^2 := by
  classical
  let M := ∑ mask : Fin n → Bool, maskDegreeWeight k mask
  have sumq : (M : ℚ) =
      ∑ mask : Fin n → Bool,
        (((k : ℚ) * maskCount mask)^2 + ((k : ℚ) * ((n : ℚ) - maskCount mask))^2) := by
    dsimp [M]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun m _ => maskDegreeWeight_rat k m)
  have cq := maskSquare_degree_contraction n k two
  rw [← sumq] at cq
  have qc := (div_le_iff₀ (show (0 : ℚ) < 2^n by positivity)).mp cq
  have boundQ : (4 : ℚ) * M ≤ 3 * ((k : ℚ) * n)^2 * 2^n := calc
    _ ≤ (4 : ℚ) * ((3/4) * ((k : ℚ) * n)^2 * 2^n) :=
      mul_le_mul_of_nonneg_left qc (by positivity)
    _ = _ := by ring
  have boundN : 4 * M ≤ 3 * (k*n)^2 * 2^n := by exact_mod_cast boundQ
  have boundE : (4 : ℝ≥0∞) * M ≤ 3 * ((k*n : ℕ) : ℝ≥0∞)^2 * 2^n := by exact_mod_cast boundN
  have hc : Fintype.card (Fin n → Bool) = 2^n := by simp
  simp only [PMF.uniformOfFintype_apply, hc, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [show (∑ mask : Fin n → Bool, (maskDegreeWeight k mask : ℝ≥0∞)) = (M : ℝ≥0∞) by
    simp [M]]
  rw [mul_comm (2 ^ n)⁻¹ (M : ℝ≥0∞), ← div_eq_mul_inv, ENNReal.div_le_iff (by positivity) (by simp)]
  rw [show (3/4 : ℝ≥0∞) * ((k*n : ℕ) : ℝ≥0∞)^2 * 2^n =
      (3 * ((k*n : ℕ) : ℝ≥0∞)^2 * 2^n) / 4 by rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).2
  simpa only [mul_comm (M : ℝ≥0∞) 4] using boundE

end ANTLocal.Ch20.EqualDegreeOutput
end
