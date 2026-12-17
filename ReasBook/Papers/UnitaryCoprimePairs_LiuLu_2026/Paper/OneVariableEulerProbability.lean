/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.OneVariableEulerExpansion
import UnitaryCoprimePairs_LiuLu_2026.Paper.OneVariableEulerHarmonic
import UnitaryCoprimePairs_LiuLu_2026.Paper.OneVariableEulerTail

/-! Source Lemma 3.2 from the finite Möbius expansion, the divisor error
estimate, and the evaluated infinite series. -/
namespace Paper.OneVariableEuler

private noncomputable def finiteTerm (l n d : ℕ) : ℝ :=
  if Nat.Coprime d l then
    Paper.muStar d * ((n/(l*d) : ℕ) : ℝ) * Paper.countA (n : ℝ) (l*d) 1
  else 0

private theorem count_times_multiple_error (n m : ℕ) (hm : 0 < m) :
    |((n/m : ℕ) : ℝ) * Paper.countA (n : ℝ) m 1 -
        ((n : ℝ)/(m : ℝ))^2 * (Paper.phi m/(m : ℝ))| ≤
      ((n : ℝ)/(m : ℝ)) * (Paper.tau m + 1) := by
  let x : ℝ := (n : ℝ)/(m : ℝ)
  let z : ℝ := (n/m : ℕ)
  let r : ℝ := Paper.phi m/(m : ℝ)
  let v : ℝ := x*r
  let A : ℝ := Paper.countA (n : ℝ) m 1
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hz0 : 0 ≤ z := Nat.cast_nonneg _
  have hz : (⌊x⌋₊ : ℝ) = z := by simp [x, z, Nat.floor_div_natCast]
  have hzx : z ≤ x := by simpa only [hz] using Nat.floor_le hx0
  have hzerror : |z-x| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hzx)]
    have h := Nat.lt_floor_add_one x
    rw [hz] at h
    linarith
  have hr0 : 0 ≤ r := by dsimp [r, Paper.phi]; positivity
  have hr1 : r ≤ 1 := (div_le_one₀ hm0).mpr (Nat.cast_le.mpr (Nat.totient_le m))
  have hv0 : 0 ≤ v := mul_nonneg hx0 hr0
  have hvx : v ≤ x := by simpa only [v, mul_one] using mul_le_mul_of_nonneg_left hr1 hx0
  have hA : |A-v| ≤ Paper.tau m := by
    simpa only [A, v, x, r, Paper.Counting.factorA_eq_totient_ratio m hm,
      Paper.phi, Nat.totient_one, Nat.cast_one, mul_one] using
      Paper.Counting.countA_error_le_tau (n : ℝ) m 1 (Nat.cast_nonneg n) hm
        (by decide) (Nat.coprime_one_right m)
  change |z*A - x^2*r| ≤ x*(Paper.tau m+1)
  rw [show x^2*r = x*v by dsimp [v]; ring]
  calc
    |z*A - x*v| = |z*(A-v) + (z-x)*v| := by congr 1; ring
    _ ≤ |z*(A-v)| + |(z-x)*v| := abs_add_le _ _
    _ = z * |A-v| + |z-x| * v := by
      rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_nonneg hv0]
    _ ≤ x*Paper.tau m + 1*x := add_le_add
      (mul_le_mul hzx hA (abs_nonneg _) hx0)
      (mul_le_mul hzerror hvx hv0 zero_le_one)
    _ = _ := by ring

private theorem finite_term_error (l n d : ℕ) (hl : 0 < l) (hd : 0 < d) :
    |finiteTerm l n d - (n : ℝ)^2 * (Paper.phi l/(l : ℝ)^3 * coefficient l d)| ≤
      (n : ℝ) * (Paper.tau l + 1) * (Paper.tau d/(d : ℝ)) := by
  have hl0 : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hc : Nat.Coprime d l
  · have hmain : Paper.muStar d *
        (((n : ℝ)/((l*d : ℕ) : ℝ))^2 * (Paper.phi (l*d)/((l*d : ℕ) : ℝ))) =
          (n : ℝ)^2 * (Paper.phi l/(l : ℝ)^3 * coefficient l d) := by
      rw [coefficient_source hd, if_pos hc]
      simp only [Paper.phi, Nat.totient_mul hc.symm, Nat.cast_mul]
      field_simp [hl0.ne', hd0.ne'] <;> ring
    have hμ : |Paper.muStar d| = 1 := by simp [Paper.muStar, abs_pow]
    have hfactor : Paper.muStar d * ((n/(l*d) : ℕ) : ℝ) * Paper.countA (n : ℝ) (l*d) 1 -
          Paper.muStar d * (((n : ℝ)/((l*d : ℕ) : ℝ))^2 *
            (Paper.phi (l*d)/((l*d : ℕ) : ℝ))) =
        Paper.muStar d * (((n/(l*d) : ℕ) : ℝ) * Paper.countA (n : ℝ) (l*d) 1 -
          ((n : ℝ)/((l*d : ℕ) : ℝ))^2 * (Paper.phi (l*d)/((l*d : ℕ) : ℝ))) := by ring
    simp only [finiteTerm, if_pos hc]
    rw [← hmain, hfactor, abs_mul, hμ, one_mul]
    have htau : Paper.tau (l*d) ≤ Paper.tau l * Paper.tau d := by
      simp only [Paper.tau, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (Paper.card_divisors_mul_le l d hl hd)
    have hcard : 1 ≤ d.divisors.card := Finset.card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hd.ne'⟩⟩
    have hdτ : (1 : ℝ) ≤ Paper.tau d := by
      unfold Paper.tau
      exact_mod_cast hcard
    have hτbound : Paper.tau (l*d) + 1 ≤ (Paper.tau l + 1) * Paper.tau d := by
      calc
        _ ≤ Paper.tau l * Paper.tau d + Paper.tau d := add_le_add htau hdτ
        _ = _ := by ring
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l from hl)
    have hden : (d : ℝ) ≤ ((l*d : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hl1 hd0.le
    have hx : (n : ℝ)/((l*d : ℕ) : ℝ) ≤ (n : ℝ)/(d : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hd0 hden
    calc
      _ ≤ ((n : ℝ)/((l*d : ℕ) : ℝ)) * (Paper.tau (l*d) + 1) :=
        count_times_multiple_error n (l*d) (Nat.mul_pos hl hd)
      _ ≤ ((n : ℝ)/(d : ℝ)) * ((Paper.tau l + 1) * Paper.tau d) :=
        mul_le_mul hx hτbound (by unfold Paper.tau; positivity) (by positivity)
      _ = _ := by ring
  · simp only [finiteTerm, if_neg hc, coefficient_source hd, mul_zero, sub_zero, abs_zero]
    unfold Paper.tau
    positivity

private theorem coefficient_sum_Icc_eq_range (l N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, coefficient l d) = ∑ d ∈ Finset.range (N+1), coefficient l d := by
  have hs : Finset.Icc 1 N ⊆ Finset.range (N+1) := by
    intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2)
  apply Finset.sum_subset hs
  intro d hd hnot
  have hd0 : d = 0 := by
    by_contra hne
    exact hnot (Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hne, Nat.le_of_lt_succ (Finset.mem_range.mp hd)⟩)
  subst d
  exact ArithmeticFunction.map_zero

/-- Source Lemma 3.2, including an error constant uniform in the sample size. -/
theorem semi_probability_asymptotic : Paper.entry19 := by
  intro l hl ε hε
  obtain ⟨K, hK, hτ⟩ := tau_weighted_sum_le_rpow ε hε
  let pref : ℝ := Paper.phi l/(l : ℝ)^3
  let errorA : ℝ := (Paper.tau l + 1)*K
  let errorB : ℝ := pref*(2*(l : ℝ))
  have hpref : 0 ≤ pref := by dsimp [pref, Paper.phi]; positivity
  have hA : 0 < errorA := by dsimp [errorA, Paper.tau]; positivity
  have hB : 0 ≤ errorB := by dsimp [errorB]; positivity
  refine ⟨errorA+errorB, add_pos_of_pos_of_nonneg hA hB, 1, ?_⟩
  intro n _ hn hln
  let N := n/l
  let s := Finset.Icc 1 N
  let M : ℝ := pref * ∑ d ∈ s, coefficient l d
  let scale : ℝ := (n : ℝ)^(-1+ε)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hl0 : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hτn : (∑ d ∈ s, Paper.tau d/(d : ℝ)) ≤ K*(n : ℝ)^ε := by
    apply (hτ N).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg N)
      (Nat.cast_le.mpr (Nat.div_le_self n l)) hε.le) hK.le
  have hnum : |(∑ d ∈ s, finiteTerm l n d) - (n : ℝ)^2*M| ≤
      (n : ℝ)*(Paper.tau l+1)*(K*(n : ℝ)^ε) := by
    have hsum : (∑ d ∈ s, (finiteTerm l n d - (n : ℝ)^2*(pref*coefficient l d))) =
        (∑ d ∈ s, finiteTerm l n d) - (n : ℝ)^2*M := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← hsum]
    calc
      _ ≤ ∑ d ∈ s, |finiteTerm l n d - (n : ℝ)^2*(pref*coefficient l d)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ s, (n : ℝ)*(Paper.tau l+1)*(Paper.tau d/(d : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        exact finite_term_error l n d hl (Finset.mem_Icc.mp hd).1
      _ = (n : ℝ)*(Paper.tau l+1)*∑ d ∈ s, Paper.tau d/(d : ℝ) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hτn (by unfold Paper.tau; positivity)
  have hfinite : |Paper.pairProbability .semi l n - M| ≤ errorA*scale := by
    have hexact : Paper.pairProbability .semi l n =
        (∑ d ∈ s, finiteTerm l n d)/(n : ℝ)^2 := semi_probability_eq_mobius_sum l n hl
    rw [hexact, show (∑ d ∈ s, finiteTerm l n d)/(n : ℝ)^2 - M =
      ((∑ d ∈ s, finiteTerm l n d) - (n : ℝ)^2*M)/(n : ℝ)^2 by field_simp [hn0.ne'] <;> ring,
      abs_div, abs_of_nonneg (pow_nonneg hn0.le 2)]
    apply (div_le_div_of_nonneg_right hnum (pow_nonneg hn0.le 2)).trans
    apply le_of_eq
    dsimp [errorA, scale]
    rw [Real.rpow_add hn0, Real.rpow_neg_one]
    field_simp [hn0.ne'] <;> ring
  have htail : |M-Paper.cSemi l| ≤ errorB*scale := by
    have hlnR : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hln
    have hcut : (1 : ℝ) ≤ (n : ℝ)/(l : ℝ) :=
      (le_div_iff₀ hl0).mpr (by simpa only [one_mul] using hlnR)
    have hfloor : ⌊(n : ℝ)/(l : ℝ)⌋₊ = N := by simp [N, Nat.floor_div_natCast]
    have htrunc : |(∑ d ∈ s, coefficient l d) - ∑' d : ℕ, coefficient l d| ≤
        2/((n : ℝ)/(l : ℝ)) := by
      simpa only [Real.norm_eq_abs, hfloor, ← coefficient_sum_Icc_eq_range] using
        coefficient_truncation_error_real_le l ((n : ℝ)/(l : ℝ)) hcut
    have hweighted : Paper.cSemi l = pref * (∑' d : ℕ, coefficient l d) :=
      (weighted_coefficient_series_eq_cSemi l).symm
    rw [hweighted]
    change |pref*(∑ d ∈ s, coefficient l d) - pref*(∑' d : ℕ, coefficient l d)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hpref]
    apply (mul_le_mul_of_nonneg_left htrunc hpref).trans
    have hscale : (n : ℝ)⁻¹ ≤ scale := by
      dsimp [scale]
      rw [Real.rpow_add hn0, Real.rpow_neg_one]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.one_le_rpow hn1 hε.le) (inv_nonneg.mpr hn0.le)
    calc
      _ = errorB*(n : ℝ)⁻¹ := by
        dsimp [errorB]
        field_simp [hn0.ne', hl0.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale hB
  calc
    _ ≤ |Paper.pairProbability .semi l n - M| + |M - Paper.cSemi l| := abs_sub_le _ _ _
    _ ≤ errorA*scale + errorB*scale := add_le_add hfinite htail
    _ = _ := (add_mul _ _ _).symm

/-- The reverse orientation has the same probability and asymptotic constant. -/
theorem reversed_semi_probability_asymptotic : Paper.entry20 := by
  constructor
  · intro l n _ _ _
    exact (Paper.reversedPairProbability_eq l n).symm
  · intro l hl
    rw [show Paper.reversedPairProbability l = Paper.pairProbability .semi l from
      funext (Paper.reversedPairProbability_eq l)]
    exact semi_probability_asymptotic l hl

end Paper.OneVariableEuler
