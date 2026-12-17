/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.OneVariableEuler
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-! Evaluation of the Euler constant and a uniform tail estimate for the
coefficient in Lemma 3.2. -/
namespace Paper.OneVariableEuler

/-- The positive prime-power coefficients are a geometric progression. -/
theorem coefficient_prime_pow_geometric (l p k : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime p l) :
    coefficient l (p ^ (k + 1)) =
      (-((p : ℝ) - 1) / (p : ℝ)^3) * (((p : ℝ)^2)⁻¹)^k := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : (((p : ℝ)^2)⁻¹)^k = (((p : ℝ)^k)^2)⁻¹ := by
    rw [inv_pow, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
  rw [coefficient_prime_pow_succ l p k hp, if_pos hc, pow_succ (p : ℝ) k, mul_pow, hpow]
  field_simp [hp0, pow_ne_zero k hp0]

/-- The local factor at a prime coprime to l. -/
theorem local_factor_coprime (l p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p l) :
    (∑' k : ℕ, coefficient l (p ^ k)) = 1 - 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
  let ratio : ℝ := ((p : ℝ)^2)⁻¹
  let first : ℝ := -((p : ℝ) - 1) / (p : ℝ)^3
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hp2 : 1 < (p : ℝ)^2 := one_lt_pow₀ hp1 (by decide : (2 : ℕ) ≠ 0)
  have hratio_pos : 0 < ratio := inv_pos.mpr (pow_pos hp0 _)
  have hratio_lt : ratio < 1 := inv_lt_one_of_one_lt₀ hp2
  have hratio : ‖ratio‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos hratio_pos] using hratio_lt
  have hterm (k : ℕ) : coefficient l (p ^ (k + 1)) = first * ratio^k :=
    coefficient_prime_pow_geometric l p k hp hc
  have htail : Summable (fun k : ℕ ↦ coefficient l (p ^ (k + 1))) :=
    ((summable_geometric_of_norm_lt_one hratio).mul_left first).congr
      (fun k ↦ (hterm k).symm)
  have hsum : Summable (fun k : ℕ ↦ coefficient l (p ^ k)) :=
    (summable_nat_add_iff 1).mp htail
  calc
    (∑' k : ℕ, coefficient l (p ^ k)) =
        coefficient l (p ^ 0) + ∑' k : ℕ, coefficient l (p ^ (k + 1)) :=
      hsum.tsum_eq_zero_add
    _ = 1 + first * (1 - ratio)⁻¹ := by
      rw [pow_zero, (coefficient_isMultiplicative l).map_one]
      simp_rw [hterm]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hratio]
    _ = 1 - 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
      have hratio_ne : 1 - ratio ≠ 0 := sub_ne_zero.mpr (ne_of_gt hratio_lt)
      have hp2_ne : (p : ℝ)^2 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp2)
      have hpplus : (p : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
      dsimp [first, ratio] at hratio_ne ⊢
      field_simp [hp0.ne', hpplus, hp2_ne, hratio_ne] <;> ring

/-- At an excluded prime the only nonzero term is the zero exponent. -/
theorem local_factor_not_coprime (l p : ℕ) (hp : p.Prime) (hc : ¬ Nat.Coprime p l) :
    (∑' k : ℕ, coefficient l (p ^ k)) = 1 := by
  calc
    (∑' k : ℕ, coefficient l (p ^ k)) = coefficient l (p ^ 0) := by
      apply tsum_eq_single 0
      intro k hk
      cases k with
      | zero => exact (hk rfl).elim
      | succ k => simpa only [if_neg hc] using coefficient_prime_pow_succ l p k hp
    _ = 1 := by rw [pow_zero, (coefficient_isMultiplicative l).map_one]

/-- The local factor with the coprime filter retained. -/
theorem local_factor (l p : ℕ) (hp : p.Prime) :
    (∑' k : ℕ, coefficient l (p ^ k)) =
      if Nat.Coprime p l then 1 - 1 / ((p : ℝ) * ((p : ℝ) + 1)) else 1 := by
  by_cases hc : Nat.Coprime p l
  · rw [if_pos hc]
    exact local_factor_coprime l p hp hc
  · rw [if_neg hc]
    exact local_factor_not_coprime l p hp hc

private def coprimePrimeEquiv (l : ℕ) :
    {p : Nat.Primes // Nat.Coprime p.val l} ≃ {p : ℕ // p.Prime ∧ Nat.Coprime p l} where
  toFun p := ⟨p.val.val, ⟨p.val.property, p.property⟩⟩
  invFun p := ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

/-- Exact evaluation of the source coprime series as the paper's prime product. -/
theorem coefficient_series_eq_primeProduct (l : ℕ) :
    (∑' n : ℕ, coefficient l n) = Paper.primeProduct l (fun p ↦ 1 - 1 / (p * (p + 1))) := by
  calc
    (∑' n : ℕ, coefficient l n) = ∏' p : Nat.Primes, ∑' k : ℕ, coefficient l (p.val^k) :=
      (coefficient_euler_product l).symm
    _ = ∏' p : Nat.Primes,
        if Nat.Coprime p.val l then 1 - 1 / ((p.val : ℝ) * ((p.val : ℝ) + 1)) else 1 :=
      tprod_congr (fun p ↦ local_factor l p.val p.property)
    _ = ∏' p : {p : Nat.Primes // Nat.Coprime p.val l},
        (1 - 1 / ((p.val.val : ℝ) * ((p.val.val : ℝ) + 1))) := by
      let coprimePrimes : Set Nat.Primes := {p | Nat.Coprime p.val l}
      let factor (p : Nat.Primes) : ℝ := 1 - 1 / ((p.val : ℝ) * ((p.val : ℝ) + 1))
      calc
        _ = ∏' p : Nat.Primes, coprimePrimes.mulIndicator factor p := by
          apply tprod_congr
          intro p
          by_cases hc : Nat.Coprime p.val l <;> simp [coprimePrimes, factor, Set.mulIndicator, hc]
        _ = _ := (tprod_subtype coprimePrimes factor).symm
    _ = Paper.primeProduct l (fun p ↦ 1 - 1 / (p * (p + 1))) :=
      (coprimePrimeEquiv l).tprod_eq (fun p ↦ 1 - 1 / ((p.val : ℝ) * ((p.val : ℝ) + 1)))

/-- The exact constant in the semi-unitary probability asymptotic. -/
theorem weighted_coefficient_series_eq_cSemi (l : ℕ) :
    Paper.phi l / (l : ℝ)^3 * (∑' n : ℕ, coefficient l n) = Paper.cSemi l := by
  simp only [coefficient_series_eq_primeProduct, Paper.cSemi]

private theorem inverse_square_le_telescope {x : ℝ} (hx : 0 < x) :
    1 / (x + 1)^2 ≤ 1 / x - 1 / (x + 1) := by
  have hx1 : 0 < x + 1 := by positivity
  have hden : x * (x + 1) ≤ (x + 1)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx1.le
  calc
    1 / (x + 1)^2 ≤ 1 / (x * (x + 1)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hx hx1) hden
    _ = 1 / x - 1 / (x + 1) := by field_simp [hx.ne', hx1.ne'] <;> ring

/-- Absolute tail beyond an integer cutoff N, with a constant independent of l. -/
theorem coefficient_norm_tail_le (l N : ℕ) (hN : 0 < N) :
    (∑' k : ℕ, ‖coefficient l (k + (N + 1))‖) ≤ 1 / (N : ℝ) := by
  let reciprocal (k : ℕ) : ℝ := 1 / ((k + N : ℕ) : ℝ)
  have hterm (k : ℕ) :
      ‖coefficient l (k + (N + 1))‖ ≤ reciprocal k - reciprocal (k + 1) := by
    have hpos : 0 < ((k + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    apply (norm_coefficient_le l (k + (N + 1))).trans
    simpa only [reciprocal, Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
      using inverse_square_le_telescope hpos
  apply Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _)
  intro M
  calc
    (∑ k ∈ Finset.range M, ‖coefficient l (k + (N + 1))‖) ≤
        ∑ k ∈ Finset.range M, (reciprocal k - reciprocal (k + 1)) :=
      Finset.sum_le_sum (fun k _ ↦ hterm k)
    _ = reciprocal 0 - reciprocal M := Finset.sum_range_sub' reciprocal M
    _ ≤ 1 / (N : ℝ) := by
      have hnonneg : 0 ≤ reciprocal M := by dsimp [reciprocal]; positivity
      simpa only [reciprocal, zero_add] using sub_le_self (reciprocal 0) hnonneg

/-- The finite series through N differs from the infinite series by at most 1/N. -/
theorem coefficient_truncation_error_le (l N : ℕ) (hN : 0 < N) :
    ‖(∑ n ∈ Finset.range (N + 1), coefficient l n) - (∑' n : ℕ, coefficient l n)‖ ≤
      1 / (N : ℝ) := by
  have hsplit := (coefficient_abs_summable l).of_norm.sum_add_tsum_nat_add (N + 1)
  rw [← hsplit, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  have htail : Summable (fun k : ℕ ↦ ‖coefficient l (k + (N + 1))‖) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ ‖coefficient l n‖) (N + 1)).mpr
      (coefficient_abs_summable l)
  exact (norm_tsum_le_tsum_norm (f := fun k : ℕ ↦ coefficient l (k + (N + 1)))
    htail).trans (coefficient_norm_tail_le l N hN)

/-- Real-cutoff version used in the paper, uniformly in l. -/
theorem coefficient_truncation_error_real_le (l : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    ‖(∑ n ∈ Finset.range (⌊x⌋₊ + 1), coefficient l n) - (∑' n : ℕ, coefficient l n)‖ ≤
      2 / x := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hN1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (⌊x⌋₊ : ℝ) := zero_lt_one.trans_le hN1
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hcut := Nat.lt_floor_add_one x
  apply (coefficient_truncation_error_le l ⌊x⌋₊ hN).trans
  apply (div_le_div_iff₀ hNpos hxpos).mpr
  linarith

end Paper.OneVariableEuler
