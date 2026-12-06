/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_2_1_Pi
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.QuantitativeBertrandWitnesses
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Theorem 5.2.1 (Bertrand's postulate, quantitative form)

For every positive integer `m`, the interval `(m, 2 * m]` contains strictly more than
`m / (3 * Real.log (2 * m))` primes. The statements below expose the same bound at the concrete
natural interval count `Nat.primeCountBetween` and at the canonical difference `π (2 * m) - π m`.
-/

open scoped Nat.Prime

namespace Nat

open Real

@[expose] public section

private theorem centralBinom_le_count_factor (m : ℕ) (hm : 3 ≤ m) :
    centralBinom m ≤
      (2 * m) ^ ((sqrt (2 * m) + 1) / 2) * 4 ^ (2 * m / 3) * (2 * m) ^ (primesBetween m).card := by
  let S := primesLE (2 * m)
  let T := primesLE (2 * m / 3)
  let f (p : ℕ) := p ^ (centralBinom m).factorization p
  have hT : S.filter (fun p ↦ p ≤ 2 * m / 3) = T := by
    ext p
    simp only [S, T, Finset.mem_filter, mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, h⟩
      exact ⟨h, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨⟨by omega, hp⟩, h⟩
  have hLarge : (∏ p ∈ S.filter (fun p ↦ ¬ p ≤ 2 * m / 3), f p) =
      ∏ p ∈ primesBetween m, f p := by
    symm
    apply Finset.prod_subset
    · intro p hp
      obtain ⟨hmp, hp2m, hp⟩ := mem_primesBetween.mp hp
      exact Finset.mem_filter.mpr ⟨mem_primesLE.mpr ⟨hp2m,hp⟩, by omega⟩
    · intro p hp h
      obtain ⟨hs, hmid⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp2m, hp⟩ := mem_primesLE.mp hs
      have hle : p ≤ m := by
        by_contra! hle
        exact h (mem_primesBetween.mpr ⟨hle, hp2m, hp⟩)
      change p ^ (centralBinom m).factorization p = 1
      rw [show (centralBinom m).factorization p = 0 from
        Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hle (by omega),
        pow_zero]
  have hProd : centralBinom m = ∏ p ∈ S, f p := by
    rw [show S = (Finset.range (2 * m + 1)).filter Nat.Prime from primesLE_eq_filter_range _,
      Finset.prod_filter_of_ne]
    · exact (m.prod_pow_factorization_centralBinom).symm
    · intro p _ hp
      by_contra hnp
      exact hp (by simp [f, factorization_eq_zero_of_not_prime _ hnp])
  have hPow : ∀ p : ℕ, f p ≤ 2 * m := by
    intro p
    exact Nat.pow_factorization_choose_le (by omega)
  have hSmall : (∏ p ∈ T, f p) ≤ (2 * m) ^ ((sqrt (2 * m) + 1) / 2) * 4 ^ (2 * m / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (· ≤ sqrt (2 * m))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' (fun p _ ↦ hPow p)).trans ?_
      rw [Finset.prod_const]
      apply pow_right_mono₀ (by omega : 1 ≤ 2 * m)
      refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 ((sqrt (2 * m) + 1) / 2))
        (fun p : ℕ ↦ (p + 1) / 2) ?_ ?_).trans (by simp [Nat.card_Icc])
      · intro p hp
        obtain ⟨hpt, hps⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have htwo := (prime_of_mem_primesLE hpt).two_le
        change (p + 1) / 2 ∈ Finset.Icc 1 ((sqrt (2 * m) + 1) / 2)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro p hp q hq hy
        change (p + 1) / 2 = (q + 1) / 2 at hy
        have hpp := prime_of_mem_primesLE (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        have hpq := prime_of_mem_primesLE (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
        obtain hp | hp := eq_or_ne p 2 <;> obtain hq | hq := eq_or_ne q 2
        · omega
        · have := hpq.mod_two_eq_one_iff_ne_two.mpr hq
          have := hpq.two_le
          omega
        · have := hpp.mod_two_eq_one_iff_ne_two.mpr hp
          have := hpp.two_le
          omega
        · have := hpp.mod_two_eq_one_iff_ne_two.mpr hp
          have := hpq.mod_two_eq_one_iff_ne_two.mpr hq
          omega
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod' (fun p hp ↦ (?_ : f p ≤ p))).trans ?_
      · obtain ⟨hpt, hps⟩ := Finset.mem_filter.mp hp
        have hf := Nat.factorization_choose_le_one (n := 2 * m) (k := m)
          (Nat.sqrt_lt'.mp (not_le.mp hps))
        exact (pow_right_mono₀ (prime_of_mem_primesLE hpt).one_lt.le hf).trans (pow_one p).le
      · exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun p hp _ ↦ (prime_of_mem_primesLE hp).one_lt.le)
  rw [hProd, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ 2 * m / 3), hT, hLarge]
  exact mul_le_mul' hSmall (by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod' (fun p _ ↦ hPow p) :
        (∏ p ∈ primesBetween m, f p) ≤ ∏ p ∈ primesBetween m, 2 * m))

private theorem log_binomial_margin {y : ℝ} (hy : 8192 ≤ y) :
    Real.log y + ((Real.sqrt y + 1) / 2) * Real.log y ≤ (Real.log 4 - 1) / 6 * y := by
  let f (x : ℝ) := ((3 : ℝ) / 2) * Real.log x + (1 / 2) * (Real.sqrt x * Real.log x) - (Real.log 4 - 1) / 6 * x
  have hLog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hcoef : 0 ≤ (Real.log 4 - 1) / 6 := by rw [hLog4]; linarith [log_two_gt_d9]
  have hconc : ConcaveOn ℝ (Set.Ioi (1 : ℝ)) f := by
    have hconv : Convex ℝ (Set.Ioi (1 : ℝ)) := convex_Ioi (1 : ℝ)
    have hlog := strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num)) hconv
    exact ((hlog.smul (by norm_num : (0 : ℝ) ≤ 3 / 2)).add
      (strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))).sub
      ((convexOn_id hconv).smul hcoef)
  have h1 : 0 ≤ f 16 := by
    dsimp [f]
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    have hsq : Real.sqrt ((2 : ℝ) ^ (4 : ℕ)) = 4 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    rw [hsq, hLog4]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h2 : f 8192 ≤ 0 := by
    have hlog : Real.log (8192 : ℝ) = 13 * Real.log 2 := by
      rw [show (8192 : ℝ) = 2 ^ (13 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hsq : Real.sqrt (8192 : ℝ) ≤ 91 := (sqrt_le_iff).mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hsq (log_nonneg (by norm_num : (1 : ℝ) ≤ 8192))
    rw [hlog] at hmul
    dsimp [f]
    rw [hlog, hLog4]
    linarith [log_two_gt_d9]
  have hf := (hconc.right_le_of_le_left'' (by norm_num : (16 : ℝ) ∈ Set.Ioi 1)
    (show y ∈ Set.Ioi 1 from (by norm_num : (1 : ℝ) < 8192).trans_le hy)
    (by norm_num : (16 : ℝ) < 8192) hy (h2.trans h1)).trans h2
  have hr := sub_nonpos.mp hf
  linarith

/-- Quantitative Bertrand bound above the cutoff of the binomial estimate. -/
theorem bertrand_primeCountBetween_large (m : ℕ) (hm : 4096 ≤ m) :
    (m : ℝ) / (3 * Real.log (2 * m)) < (primeCountBetween m : ℝ) := by
  let x : ℝ := 2 * m
  have hx : 8192 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 8192 ≤ 2 * m)
  have hxp : 0 < x := (by norm_num : (0 : ℝ) < 8192).trans_le hx
  have hxlog : 0 < Real.log x := Real.log_pos ((by norm_num : (1 : ℝ) < 8192).trans_le hx)
  have hfour : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL : (4 : ℝ) ^ m < x * (centralBinom m : ℝ) := by
    have hb := Nat.four_pow_lt_mul_centralBinom m (by omega)
    dsimp [x]
    exact_mod_cast hb.trans_le (Nat.mul_le_mul_right (centralBinom m) (by omega : m ≤ 2 * m))
  have hU : (centralBinom m : ℝ) ≤
      x ^ ((sqrt (2 * m : ℕ) + 1) / 2) * (4 : ℝ) ^ (2 * m / 3 : ℕ) * x ^ (primesBetween m).card := by
    dsimp [x]
    exact_mod_cast centralBinom_le_count_factor m (by omega)
  have hb : 0 < (centralBinom m : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hLogL : (m : ℝ) * Real.log 4 < Real.log x + Real.log (centralBinom m : ℝ) := by
    simpa only [Real.log_pow, log_mul hxp.ne' hb.ne'] using
      log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 4) _) hL
  have hLogU : Real.log (centralBinom m : ℝ) ≤
      (((sqrt (2 * m : ℕ) + 1) / 2 : ℕ) : ℝ) * Real.log x + ((2 * m / 3 : ℕ) : ℝ) * Real.log 4
        + ((primesBetween m).card : ℝ) * Real.log x := by
    have h := log_le_log hb hU
    rw [log_mul (mul_ne_zero (pow_ne_zero _ hxp.ne') (by positivity)) (pow_ne_zero _ hxp.ne'),
      log_mul (pow_ne_zero _ hxp.ne') (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
    exact h
  have hSmooth := log_binomial_margin hx
  have hSqrt : (sqrt (2 * m : ℕ) : ℝ) ≤ Real.sqrt x := by
    simpa only [x, Nat.cast_mul, Nat.cast_ofNat] using Real.nat_sqrt_le_real_sqrt (a := 2 * m)
  have hRounded : (((sqrt (2 * m : ℕ) + 1) / 2 : ℕ) : ℝ) ≤ (Real.sqrt x + 1) / 2 := by
    have h : (((sqrt (2 * m : ℕ) + 1) / 2 : ℕ) : ℝ) ≤
        ((sqrt (2 * m : ℕ) : ℝ) + 1) / 2 := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := sqrt (2 * m : ℕ) + 1) (n := 2))
    apply h.trans
    linarith
  have hNatDiv : ((2 * m / 3 : ℕ) : ℝ) ≤ x / 3 := by
    simpa only [x, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 2 * m) (n := 3))
  have hs := mul_le_mul_of_nonneg_right hRounded hxlog.le
  have hdu := mul_le_mul_of_nonneg_right hNatDiv hfour.le
  rw [primeCountBetween_eq_card_primesBetween, ← show x = 2 * (m : ℝ) from rfl]
  apply (div_lt_iff₀ (mul_pos (by norm_num) hxlog)).mpr
  dsimp [x] at hSmooth hdu
  nlinarith only [hLogL, hLogU, hSmooth, hs, hdu]


/-- Theorem 5.2.1: Bertrand's postulate. The quantitative Bertrand bound at the concrete interval
prime count: for every positive integer `m`, the number `Nat.primeCountBetween m` of primes in
`(m, 2 * m]` is strictly greater than `m / (3 * Real.log (2 * m))`. -/
theorem bertrand_postulate_primeCountBetween_gt (m : ℕ) (hm : 0 < m) :
    (m : ℝ) / (3 * Real.log (2 * m)) < (primeCountBetween m : ℝ) := by
  by_cases h : 4096 ≤ m
  · exact bertrand_primeCountBetween_large m h
  · exact bertrand_primeCountBetween_small m hm (lt_of_not_ge h)

/-- The quantitative Bertrand bound in the canonical prime-counting form: for every positive
integer `m`, the difference `π (2 * m) - π m` of prime counts is strictly greater than
`m / (3 * Real.log (2 * m))`. -/
theorem bertrand_postulate_primeCounting_gt (m : ℕ) (hm : 0 < m) :
    (m : ℝ) / (3 * Real.log (2 * m)) < (π (2 * m) : ℝ) - (π m : ℝ) := by
  have h := bertrand_postulate_primeCountBetween_gt m hm
  rw [primeCountBetween_eq_primeCounting, Nat.cast_sub] at h
  · exact h
  · exact monotone_primeCounting (by omega)

end

end Nat
