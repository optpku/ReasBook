/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.OneVariableEuler
import Mathlib.Tactic.Linarith

/-! A uniform estimate for the divisor-weighted error in Lemma 3.2.
The reciprocal convolution is bounded by a square of harmonic sums. A
convergent p-series comparison then gives the required power bound. -/
namespace Paper.OneVariableEuler

private noncomputable def reciprocal : ArithmeticFunction ℝ where
  toFun n := 1 / (n : ℝ)
  map_zero' := by simp

@[simp] private theorem reciprocal_apply (n : ℕ) : reciprocal n = 1 / (n : ℝ) := rfl

private theorem reciprocal_mul_apply (n : ℕ) :
    (reciprocal * reciprocal) n = Paper.tau n / (n : ℝ) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ reciprocal a * reciprocal b)]
  calc
    _ = ∑ d ∈ n.divisors, (1 / (n : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [reciprocal_apply, reciprocal_apply, div_mul_div_comm, one_mul, ← Nat.cast_mul,
        Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = _ := by simp [Paper.tau, nsmul_eq_mul, div_eq_mul_inv]

/-- The elementary harmonic-square bound underlying the paper's log-square estimate. -/
theorem tau_weighted_sum_le_harmonic_sq (N : ℕ) :
    (∑ d ∈ Finset.Ioc 0 N, Paper.tau d / (d : ℝ)) ≤
      (∑ k ∈ Finset.Ioc 0 N, reciprocal k)^2 := by
  let s := Finset.Ioc 0 N
  simp_rw [← reciprocal_mul_apply]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
  calc
    _ ≤ ∑ u ∈ s ×ˢ s, reciprocal u.1 * reciprocal u.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦ by
        simp only [reciprocal_apply]
        positivity
    _ = _ := by rw [Finset.sum_product, pow_two, Finset.sum_mul_sum]

/-- For each epsilon > 0 a single constant works for every integer cutoff. -/
theorem tau_weighted_sum_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
      (∑ d ∈ Finset.Icc 1 N, Paper.tau d / (d : ℝ)) ≤ K * (N : ℝ)^ε := by
  let q : ℝ := ε / 2
  let g (n : ℕ) : ℝ := 1 / (n : ℝ)^(1+q)
  let C : ℝ := 1 + ∑' n : ℕ, g n
  have hq : 0 < q := by dsimp [q]; positivity
  have hg : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by dsimp [g]; positivity
  have hs : Summable g := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑' n : ℕ, g n := tsum_nonneg hg
    dsimp [C]
    linarith
  refine ⟨C^2, pow_pos hC _, ?_⟩
  intro N
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ioc] <;> omega
  rw [hI]
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNq : 0 ≤ (N : ℝ)^q := Real.rpow_nonneg hN0 _
  have hterm (k : ℕ) (hk : k ∈ Finset.Ioc 0 N) : reciprocal k ≤ (N : ℝ)^q * g k := by
    have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hk).1
    have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
    have heq : reciprocal k = (k : ℝ)^q * g k := by
      simp only [reciprocal_apply, g, Real.rpow_add hk0, Real.rpow_one]
      field_simp [hk0.ne', (Real.rpow_pos_of_pos hk0 q).ne'] <;> ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk0.le hkN hq.le) (hg k)
  have hH0 : 0 ≤ ∑ k ∈ Finset.Ioc 0 N, reciprocal k := by
    exact Finset.sum_nonneg (fun k _ ↦ by simp only [reciprocal_apply]; positivity)
  have hH : (∑ k ∈ Finset.Ioc 0 N, reciprocal k) ≤ (N : ℝ)^q * C := by
    calc
      _ ≤ ∑ k ∈ Finset.Ioc 0 N, (N : ℝ)^q * g k :=
        Finset.sum_le_sum hterm
      _ = (N : ℝ)^q * ∑ k ∈ Finset.Ioc 0 N, g k := by rw [Finset.mul_sum]
      _ ≤ (N : ℝ)^q * (∑' k : ℕ, g k) :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun k _ ↦ hg k)) hNq
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hNq
  have hpow : (((N : ℝ)^q)^2) = (N : ℝ)^ε := by
    rw [← Real.rpow_mul_natCast hN0]
    congr 1
    simp [q] <;> ring
  calc
    _ ≤ (∑ k ∈ Finset.Ioc 0 N, reciprocal k)^2 := tau_weighted_sum_le_harmonic_sq N
    _ ≤ ((N : ℝ)^q * C)^2 := by
      simpa only [pow_two] using mul_le_mul hH hH hH0 (mul_nonneg hNq hC.le)
    _ = C^2 * (N : ℝ)^ε := by rw [mul_pow, hpow, mul_comm]

end Paper.OneVariableEuler
