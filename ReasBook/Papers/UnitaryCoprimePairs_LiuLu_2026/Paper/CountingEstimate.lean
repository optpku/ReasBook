/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.ArithmeticAsymptotics
import UnitaryCoprimePairs_LiuLu_2026.Paper.DivisorBounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Proven steps of Lemma 2.1's first counting estimate. The finite changes of
variables and Mobius/floor identities follow the paper's proof. No asymptotic
claim is introduced as an assumption. -/
open scoped BigOperators
namespace Paper
namespace Counting

/-- The first change of variables in the paper: a unitary multiple of d
has complementary factor coprime to d. -/
theorem unitary_mul_iff {d u : ℕ} (hd : 0 < d) :
    Nat.IsUnitaryDivisor (d*u) d ↔ Nat.Coprime d u := by
  simp [Nat.IsUnitaryDivisor, hd, Nat.mul_div_cancel_left _ hd]

/-- Exact positive-multiple count, valid also for a=0 by totalized division. -/
theorem card_positive_multiples (M a : ℕ) :
    ((Finset.Icc 1 M).filter (fun u ↦ a ∣ u)).card = M / a := by
  have hs : (Finset.Icc 1 M).filter (fun u ↦ a ∣ u) =
      (Finset.range M.succ).filter (fun u ↦ u ≠ 0 ∧ a ∣ u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hs]
  exact Nat.card_multiples' M a

/-- A_x(d;q) is exactly the truncated count of numbers coprime to dq. -/
theorem countA_eq_coprime_count (x : ℝ) (d q : ℕ) (hd : 0 < d)
    (hdq : Nat.Coprime d q) :
    countA x d q =
      (((Finset.Icc 1 (⌊x⌋₊ / d)).filter (fun u ↦ Nat.Coprime u (d*q))).card : ℝ) := by
  classical
  unfold countA
  congr 1
  symm
  apply Finset.card_bij (fun u _ ↦ d*u)
  · intro u hu
    obtain ⟨huI, hcu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, huM⟩ := Finset.mem_Icc.mp huI
    obtain ⟨hcd, hcq⟩ := Nat.coprime_mul_iff_right.mp hcu
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.mul_pos hd hu1
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp huM
    · exact ⟨(unitary_mul_iff hd).mpr hcd.symm,
        Nat.coprime_mul_iff_left.mpr ⟨hdq, hcq⟩⟩
  · intro u hu v hv huv
    exact Nat.eq_of_mul_eq_mul_left hd huv
  · intro t ht
    obtain ⟨htI, htunit, htq⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht1, htM⟩ := Finset.mem_Icc.mp htI
    have htd : d ∣ t := htunit.2.1
    have htprod : d*(t/d) = t := Nat.mul_div_cancel' htd
    refine ⟨t/d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, htprod⟩
    · exact Nat.div_pos (Nat.le_of_dvd ht1 htd) hd
    · exact Nat.div_le_div_right htM
    · refine Nat.coprime_mul_iff_right.mpr ⟨htunit.2.2.symm, ?_⟩
      rw [← htprod] at htq
      exact (Nat.coprime_mul_iff_left.mp htq).2

/-- The real-bound version, using the paper's floor(x/d). -/
theorem countA_eq_coprime_floor (x : ℝ) (d q : ℕ) (hd : 0 < d)
    (hdq : Nat.Coprime d q) :
    countA x d q =
      (((Finset.Icc 1 ⌊x / (d:ℝ)⌋₊).filter
        (fun u ↦ Nat.Coprime u (d*q))).card : ℝ) := by
  rw [Nat.floor_div_natCast]
  exact countA_eq_coprime_count x d q hd hdq

/-- The Mobius divisor sum (the paper's equation (2.2)), over the reals. -/
theorem sum_moebius_divisors (n : ℕ) :
    (∑ a ∈ n.divisors, (ArithmeticFunction.moebius a : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] using h

/-- Coprimality as a finite Mobius sum over common divisors. -/
theorem coprime_indicator_eq_moebius (r u : ℕ) (hr : 0 < r) :
    (if Nat.Coprime u r then (1:ℝ) else 0) =
      ∑ a ∈ r.divisors, if a ∣ u then (ArithmeticFunction.moebius a : ℝ) else 0 := by
  classical
  have hg : Nat.gcd r u ≠ 0 := (Nat.gcd_pos_of_pos_left u hr).ne'
  have hs : r.divisors.filter (fun a ↦ a ∣ u) = (Nat.gcd r u).divisors := by
    ext a
    simp [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hr.ne', hg]
  rw [← Finset.sum_filter, hs, sum_moebius_divisors]
  simp only [Nat.Coprime, Nat.gcd_comm u r]

/-- Swapping the finite sums produces the exact Mobius/floor formula. -/
theorem coprime_count_eq_moebius_floor (M r : ℕ) (hr : 0 < r) :
    (((Finset.Icc 1 M).filter (fun u ↦ Nat.Coprime u r)).card : ℝ) =
      ∑ a ∈ r.divisors, (ArithmeticFunction.moebius a : ℝ) * (M / a : ℕ) := by
  classical
  calc
    _ = ∑ u ∈ Finset.Icc 1 M, if Nat.Coprime u r then (1:ℝ) else 0 := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ u ∈ Finset.Icc 1 M,
        ∑ a ∈ r.divisors, if a ∣ u then (ArithmeticFunction.moebius a : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      exact coprime_indicator_eq_moebius r u hr
    _ = ∑ a ∈ r.divisors,
        ∑ u ∈ Finset.Icc 1 M, if a ∣ u then (ArithmeticFunction.moebius a : ℝ) else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, card_positive_multiples, mul_comm]

/-- The precise finite identity used in the first assertion's source proof. -/
theorem countA_eq_moebius_floor (x : ℝ) (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hdq : Nat.Coprime d q) :
    countA x d q = ∑ a ∈ (d*q).divisors,
      (ArithmeticFunction.moebius a : ℝ) * (⌊x / ((a:ℝ)*d)⌋₊ : ℝ) := by
  rw [countA_eq_coprime_count x d q hd hdq,
    coprime_count_eq_moebius_floor _ _ (Nat.mul_pos hd hq)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [div_mul_eq_div_div, Nat.floor_div_natCast, Nat.floor_div_natCast, Nat.div_div_eq_div_mul]
  simp [Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The uniform O(1) floor error, summed with Mobius coefficients. -/
theorem moebius_floor_error (y : ℝ) (r : ℕ) (hy : 0 ≤ y) :
    |(∑ a ∈ r.divisors, (ArithmeticFunction.moebius a : ℝ) * (⌊y / (a:ℝ)⌋₊ : ℝ)) -
      y * ∑ a ∈ r.divisors, (ArithmeticFunction.moebius a : ℝ) / (a:ℝ)| ≤ tau r := by
  calc
    _ = |∑ a ∈ r.divisors, (ArithmeticFunction.moebius a : ℝ) *
        ((⌊y / (a:ℝ)⌋₊ : ℝ) - y/(a:ℝ))| := by
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ ≤ ∑ a ∈ r.divisors, |(ArithmeticFunction.moebius a : ℝ) *
        ((⌊y / (a:ℝ)⌋₊ : ℝ) - y/(a:ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ r.divisors, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))
      have hfloor := Nat.abs_floor_sub_le (div_nonneg hy (Nat.cast_nonneg a : (0:ℝ) ≤ a))
      calc
        _ ≤ (1:ℝ) * 1 := mul_le_mul hmu hfloor (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul _
    _ = tau r := by simp [tau]

/-- A complete period of the coprimality predicate has exactly phi(r) points. -/
theorem coprime_count_full_period (r : ℕ) :
    (((Finset.Icc 1 r).filter (fun u ↦ Nat.Coprime u r)).card : ℝ) = phi r := by
  have hs : (Finset.Icc 1 r).filter (fun u ↦ Nat.Coprime u r) =
      (Finset.Ico 1 (1+r)).filter (fun u ↦ Nat.Coprime r u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨⟨h1, by omega⟩, hc.symm⟩
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨⟨h1, by omega⟩, hc.symm⟩
  rw [hs, Nat.filter_coprime_Ico_eq_totient r 1]
  rfl

/-- The coefficient of the floor main term is phi(r)/r, obtained from the
same exact count at a complete period, without assuming an Euler expansion. -/
theorem sum_moebius_divisors_div (r : ℕ) (hr : 0 < r) :
    (∑ a ∈ r.divisors, (ArithmeticFunction.moebius a : ℝ) / (a:ℝ)) =
      phi r / (r:ℝ) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hr.ne' : (r:ℝ) ≠ 0)).mpr
  calc
    _ = ∑ a ∈ r.divisors, (ArithmeticFunction.moebius a : ℝ) * (r/a : ℕ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors ha)]
      ring
    _ = (((Finset.Icc 1 r).filter (fun u ↦ Nat.Coprime u r)).card : ℝ) :=
      (coprime_count_eq_moebius_floor r r hr).symm
    _ = phi r := coprime_count_full_period r

/-- Euler's existing totient product normalizes the source's finite factor. -/
theorem factorA_eq_totient_ratio (d : ℕ) (hd : 0 < d) :
    factorA d = phi d / (d:ℝ) := by
  have hQ := Nat.totient_eq_mul_prod_factors d
  have hR : (Nat.totient d : ℝ) =
      (d:ℝ) * ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have hcast := congrArg (Rat.castHom ℝ) hQ
    simpa only [map_mul, map_prod, map_sub, map_one, map_inv₀, map_natCast] using hcast
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hd.ne' : (d:ℝ) ≠ 0)).mpr
  simpa only [phi, factorA, one_div, mul_comm] using hR.symm

/-- First assertion of Lemma 2.1, with explicit absolute constant 1.
Every dependency in the proof is a proved finite identity or a Mathlib lemma. -/
theorem countA_error_le_tau (x : ℝ) (d q : ℕ) (hx : 0 ≤ x) (hd : 0 < d)
    (hq : 0 < q) (hdq : Nat.Coprime d q) :
    |countA x d q - x * phi q / ((d:ℝ)*q) * factorA d| ≤ tau (d*q) := by
  have hexact : countA x d q = ∑ a ∈ (d*q).divisors,
      (ArithmeticFunction.moebius a : ℝ) * (⌊(x/(d:ℝ))/(a:ℝ)⌋₊ : ℝ) := by
    rw [countA_eq_moebius_floor x d q hd hq hdq]
    apply Finset.sum_congr rfl
    intro a ha
    rw [div_div]
    simp only [mul_comm]
  have hphi : phi (d*q) = phi d * phi q := by
    simp only [phi, Nat.totient_mul hdq, Nat.cast_mul]
  have hmain : (x/(d:ℝ)) *
      (∑ a ∈ (d*q).divisors, (ArithmeticFunction.moebius a : ℝ)/(a:ℝ)) =
        x * phi q / ((d:ℝ)*q) * factorA d := by
    rw [sum_moebius_divisors_div _ (Nat.mul_pos hd hq), hphi,
      factorA_eq_totient_ratio d hd]
    simp only [Nat.cast_mul]
    ring
  rw [hexact, ← hmain]
  exact moebius_floor_error (x/(d:ℝ)) (d*q)
    (div_nonneg hx (Nat.cast_nonneg d))

/-- The first conjunct of the source-facing Lemma 2.1 target. -/
theorem first_counting_estimate :
    ∃ K > (0:ℝ), ∀ (x : ℝ) (d q : ℕ), 1 < x → 0 < d → 0 < q →
      Nat.Coprime d q →
      |countA x d q - x * phi q / ((d:ℝ)*q) * factorA d| ≤ K * tau (d*q) := by
  refine ⟨1, by norm_num, ?_⟩
  intro x d q hx hd hq hdq
  simpa only [one_mul] using countA_error_le_tau x d q
    (le_trans (by norm_num : (0:ℝ) ≤ 1) hx.le) hd hq hdq

/-- A reusable coprime cutoff estimate, with explicit divisor-count error. -/
theorem coprime_floor_count_error (y : ℝ) (r : ℕ) (hy : 0 ≤ y) (hr : 0 < r) :
    |(((Finset.Icc 1 ⌊y⌋₊).filter (fun u ↦ Nat.Coprime u r)).card : ℝ) -
      y * phi r / (r:ℝ)| ≤ tau r := by
  have hsum : (((Finset.Icc 1 ⌊y⌋₊).filter (fun u ↦ Nat.Coprime u r)).card : ℝ) =
      ∑ a ∈ r.divisors, (ArithmeticFunction.moebius a : ℝ) * (⌊y/(a:ℝ)⌋₊ : ℝ) := by
    rw [coprime_count_eq_moebius_floor _ _ hr]
    simp only [Nat.floor_div_natCast]
  rw [hsum, mul_div_assoc, ← sum_moebius_divisors_div r hr]
  exact moebius_floor_error y r hy

/-- The source delta notation is the complementary lcm factor. -/
theorem lcm_eq_mul_delta (d₁ d₂ : ℕ) :
    Nat.lcm d₁ d₂ = d₂ * delta d₁ d₂ := by
  calc
    Nat.lcm d₁ d₂ = (d₂*d₁) / Nat.gcd d₁ d₂ := by
      rw [Nat.lcm_eq_mul_div, Nat.mul_comm d₁ d₂]
    _ = d₂ * delta d₁ d₂ := Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)

/-- After t=lcm(d1,d2)u, the unitary condition has a fixed obstruction
and a coprimality condition on the variable u. -/
theorem unitary_lcm_mul_iff (d₁ d₂ u : ℕ) (hd₂ : 0 < d₂) :
    Nat.IsUnitaryDivisor (Nat.lcm d₁ d₂ * u) d₂ ↔
      Nat.Coprime d₂ (delta d₁ d₂) ∧ Nat.Coprime d₂ u := by
  rw [lcm_eq_mul_delta, Nat.mul_assoc, unitary_mul_iff hd₂,
    Nat.coprime_mul_iff_right]

/-- In the admissible branch the source B local factor is exactly A's factor. -/
theorem factorB_eq_factorA_of_compatible (d₁ d₂ : ℕ)
    (hc : Nat.Coprime d₂ (delta d₁ d₂)) : factorB d₁ d₂ = factorA d₂ := by
  unfold factorB factorA
  apply Finset.prod_congr rfl
  intro p hp
  have hpc : Nat.Coprime p (delta d₁ d₂) :=
    Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) hc
  rw [hpc]
  norm_num

/-- In the obstructed branch a prime factor gives an actual zero Euler factor. -/
theorem factorB_eq_zero_of_not_compatible (d₁ d₂ : ℕ) (hd₂ : 0 < d₂)
    (hc : ¬ Nat.Coprime d₂ (delta d₁ d₂)) : factorB d₁ d₂ = 0 := by
  obtain ⟨p, hp, hpd, hpdelta⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hmem : p ∈ d₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd₂.ne'⟩
  unfold factorB
  apply Finset.prod_eq_zero hmem
  rw [Nat.gcd_eq_left hpdelta, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]
  norm_num

/-- The same fixed obstruction makes the original finite B count empty. -/
theorem countB_eq_zero_of_not_compatible (x : ℝ) (d₁ d₂ q : ℕ) (hd₂ : 0 < d₂)
    (hc : ¬ Nat.Coprime d₂ (delta d₁ d₂)) : countB x d₁ d₂ q = 0 := by
  classical
  unfold countB
  suffices hzero : (Finset.Icc 1 ⌊x⌋₊).filter (fun t ↦
      d₁ ∣ t ∧ Nat.IsUnitaryDivisor t d₂ ∧ Nat.Coprime t q) = ∅ by
    rw [hzero]; simp
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht htB
  obtain ⟨hd₁t, hunit, _⟩ := htB
  obtain ⟨u, hu⟩ := Nat.lcm_dvd hd₁t hunit.2.1
  rw [hu] at hunit
  exact hc ((unitary_lcm_mul_iff d₁ d₂ u hd₂).mp hunit).1

/-- The exact B change of variables in the branch without the fixed obstruction. -/
theorem countB_eq_coprime_count (x : ℝ) (d₁ d₂ q : ℕ) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (h₁q : Nat.Coprime d₁ q) (h₂q : Nat.Coprime d₂ q)
    (hc : Nat.Coprime d₂ (delta d₁ d₂)) :
    countB x d₁ d₂ q =
      (((Finset.Icc 1 (⌊x⌋₊ / Nat.lcm d₁ d₂)).filter
        (fun u ↦ Nat.Coprime u (d₂*q))).card : ℝ) := by
  classical
  have hL : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁ hd₂
  have hLq : Nat.Coprime (Nat.lcm d₁ d₂) q :=
    Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
      (Nat.coprime_mul_iff_left.mpr ⟨h₁q, h₂q⟩)
  unfold countB
  congr 1
  symm
  apply Finset.card_bij (fun u _ ↦ Nat.lcm d₁ d₂*u)
  · intro u hu
    obtain ⟨huI, hcu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, huM⟩ := Finset.mem_Icc.mp huI
    obtain ⟨hcd₂, hcq⟩ := Nat.coprime_mul_iff_right.mp hcu
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hL hu1, ?_⟩, ?_⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hL).mp huM
    · exact ⟨dvd_mul_of_dvd_left (Nat.dvd_lcm_left _ _) _,
        (unitary_lcm_mul_iff d₁ d₂ u hd₂).mpr ⟨hc, hcd₂.symm⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hLq, hcq⟩⟩
  · intro u hu v hv huv
    exact Nat.eq_of_mul_eq_mul_left hL huv
  · intro t ht
    obtain ⟨htI, hdt, hunit, htq⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht1, htM⟩ := Finset.mem_Icc.mp htI
    have hLt : Nat.lcm d₁ d₂ ∣ t := Nat.lcm_dvd hdt hunit.2.1
    have htprod : Nat.lcm d₁ d₂*(t/Nat.lcm d₁ d₂) = t := Nat.mul_div_cancel' hLt
    refine ⟨t/Nat.lcm d₁ d₂,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right htM⟩, ?_⟩,
      htprod⟩
    · exact Nat.div_pos (Nat.le_of_dvd ht1 hLt) hL
    · rw [← htprod] at hunit htq
      exact Nat.coprime_mul_iff_right.mpr
        ⟨((unitary_lcm_mul_iff _ _ _ hd₂).mp hunit).2.symm,
          (Nat.coprime_mul_iff_left.mp htq).2⟩

/-- Second assertion of Lemma 2.1, with explicit absolute constant 1. -/
theorem countB_error_le_tau (x : ℝ) (d₁ d₂ q : ℕ) (hx : 0 ≤ x) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hq : 0 < q) (h₁q : Nat.Coprime d₁ q) (h₂q : Nat.Coprime d₂ q) :
    |countB x d₁ d₂ q - x * phi q / ((Nat.lcm d₁ d₂:ℝ)*q) * factorB d₁ d₂|
      ≤ tau (d₂*q) := by
  by_cases hc : Nat.Coprime d₂ (delta d₁ d₂)
  · have hcount : countB x d₁ d₂ q =
        (((Finset.Icc 1 ⌊x/(Nat.lcm d₁ d₂:ℝ)⌋₊).filter
          (fun u ↦ Nat.Coprime u (d₂*q))).card : ℝ) := by
      rw [Nat.floor_div_natCast]
      exact countB_eq_coprime_count x d₁ d₂ q hd₁ hd₂ h₁q h₂q hc
    have hphi : phi (d₂*q) = phi d₂ * phi q := by
      simp only [phi, Nat.totient_mul h₂q, Nat.cast_mul]
    have hmain : (x/(Nat.lcm d₁ d₂:ℝ)) * phi (d₂*q) / (d₂*q:ℕ) =
        x * phi q / ((Nat.lcm d₁ d₂:ℝ)*q) * factorB d₁ d₂ := by
      rw [hphi, factorB_eq_factorA_of_compatible _ _ hc, factorA_eq_totient_ratio _ hd₂]
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hcount, ← hmain]
    exact coprime_floor_count_error (x/(Nat.lcm d₁ d₂:ℝ)) (d₂*q)
      (div_nonneg hx (Nat.cast_nonneg _)) (Nat.mul_pos hd₂ hq)
  · rw [countB_eq_zero_of_not_compatible _ _ _ _ hd₂ hc,
      factorB_eq_zero_of_not_compatible _ _ hd₂ hc]
    simp only [mul_zero, sub_zero, abs_zero]
    exact Nat.cast_nonneg _

/-- The second conjunct of the source-facing Lemma 2.1 target. -/
theorem second_counting_estimate :
    ∃ K > (0:ℝ), ∀ (x : ℝ) (d₁ d₂ q : ℕ), 1 < x → 0 < d₁ → 0 < d₂ → 0 < q →
      Nat.Coprime d₁ q → Nat.Coprime d₂ q →
      |countB x d₁ d₂ q - x * phi q / ((Nat.lcm d₁ d₂:ℝ)*q) * factorB d₁ d₂|
        ≤ K * tau (d₂*q) := by
  refine ⟨1, by norm_num, ?_⟩
  intro x d₁ d₂ q hx hd₁ hd₂ hq h₁q h₂q
  simpa only [one_mul] using countB_error_le_tau x d₁ d₂ q
    (le_trans (by norm_num : (0:ℝ) ≤ 1) hx.le) hd₁ hd₂ hq h₁q h₂q

/-- Two simultaneous unitary conditions have a fixed compatibility test and
then combine into one unitary condition at the lcm. -/
theorem unitary_pair_iff_lcm (d₁ d₂ t : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (Nat.IsUnitaryDivisor t d₁ ∧ Nat.IsUnitaryDivisor t d₂) ↔
      Nat.Coprime d₁ (delta d₂ d₁) ∧ Nat.Coprime d₂ (delta d₁ d₂) ∧
        Nat.IsUnitaryDivisor t (Nat.lcm d₁ d₂) := by
  have hL := Nat.lcm_pos hd₁ hd₂
  constructor
  · rintro ⟨h₁, h₂⟩
    have hLt := Nat.lcm_dvd h₁.2.1 h₂.2.1
    have htprod : Nat.lcm d₁ d₂*(t/Nat.lcm d₁ d₂) = t := Nat.mul_div_cancel' hLt
    have hh₂ := (unitary_lcm_mul_iff d₁ d₂ (t/Nat.lcm d₁ d₂) hd₂).mp
      (by rw [htprod]; exact h₂)
    have hh₁ := (unitary_lcm_mul_iff d₂ d₁ (t/Nat.lcm d₁ d₂) hd₁).mp
      (by rw [Nat.lcm_comm d₂ d₁, htprod]; exact h₁)
    exact ⟨hh₁.1, hh₂.1, hL, hLt,
      Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
        (Nat.coprime_mul_iff_left.mpr ⟨hh₁.2, hh₂.2⟩)⟩
  · rintro ⟨hc₁, hc₂, hunit⟩
    have htprod : Nat.lcm d₁ d₂*(t/Nat.lcm d₁ d₂) = t := Nat.mul_div_cancel' hunit.2.1
    have h₁u := Nat.Coprime.of_dvd_left (Nat.dvd_lcm_left d₁ d₂) hunit.2.2
    have h₂u := Nat.Coprime.of_dvd_left (Nat.dvd_lcm_right d₁ d₂) hunit.2.2
    constructor
    · have h := (unitary_lcm_mul_iff d₂ d₁ (t/Nat.lcm d₁ d₂) hd₁).mpr ⟨hc₁, h₁u⟩
      simpa only [Nat.lcm_comm d₂ d₁, htprod] using h
    · have h := (unitary_lcm_mul_iff d₁ d₂ (t/Nat.lcm d₁ d₂) hd₂).mpr ⟨hc₂, h₂u⟩
      simpa only [htprod] using h

/-- Exact reduction of the C count in its compatible branch. -/
theorem countC_eq_countA_of_compatible (x : ℝ) (d₁ d₂ q : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hc₁ : Nat.Coprime d₁ (delta d₂ d₁)) (hc₂ : Nat.Coprime d₂ (delta d₁ d₂)) :
    countC x d₁ d₂ q = countA x (Nat.lcm d₁ d₂) q := by
  classical
  have hs : (Finset.Icc 1 ⌊x⌋₊).filter (fun t ↦
      Nat.IsUnitaryDivisor t d₁ ∧ Nat.IsUnitaryDivisor t d₂ ∧ Nat.Coprime t q) =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun t ↦
        Nat.IsUnitaryDivisor t (Nat.lcm d₁ d₂) ∧ Nat.Coprime t q) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, h₁, h₂, hq⟩
      exact ⟨ht, ((unitary_pair_iff_lcm d₁ d₂ t hd₁ hd₂).mp ⟨h₁, h₂⟩).2.2, hq⟩
    · rintro ⟨ht, hunit, hq⟩
      have h := (unitary_pair_iff_lcm d₁ d₂ t hd₁ hd₂).mpr ⟨hc₁, hc₂, hunit⟩
      exact ⟨ht, h.1, h.2, hq⟩
  unfold countC countA
  rw [hs]

/-- Incompatible fixed divisors cannot both be unitary in any positive t. -/
theorem countC_eq_zero_of_not_compatible (x : ℝ) (d₁ d₂ q : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hc : ¬ Nat.Coprime d₁ (delta d₂ d₁) ∨ ¬ Nat.Coprime d₂ (delta d₁ d₂)) :
    countC x d₁ d₂ q = 0 := by
  classical
  unfold countC
  suffices hzero : (Finset.Icc 1 ⌊x⌋₊).filter (fun t ↦
      Nat.IsUnitaryDivisor t d₁ ∧ Nat.IsUnitaryDivisor t d₂ ∧ Nat.Coprime t q) = ∅ by
    rw [hzero]; simp
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht htC
  have h := (unitary_pair_iff_lcm d₁ d₂ t hd₁ hd₂).mp ⟨htC.1, htC.2.1⟩
  exact hc.elim (fun hn ↦ hn h.1) (fun hn ↦ hn h.2.1)

/-- A finite prime-factor partition used to normalize the C factor. -/
theorem primeFactors_filter_coprime (a b : ℕ) (hb : 0 < b) :
    a.primeFactors.filter (fun p ↦ Nat.Coprime p b) = a.primeFactors \ b.primeFactors := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨ha, fun hp ↦ ((Nat.mem_primeFactors.mp ha).1.coprime_iff_not_dvd.mp hc)
      (Nat.mem_primeFactors.mp hp).2.1⟩
  · rintro ⟨ha, hnot⟩
    refine ⟨ha, (Nat.mem_primeFactors.mp ha).1.coprime_iff_not_dvd.mpr ?_⟩
    intro hpd
    exact hnot (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp ha).1, hpd, hb.ne'⟩)

theorem primeFactors_gcd_eq_inter (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (Nat.gcd d₁ d₂).primeFactors = d₁.primeFactors ∩ d₂.primeFactors := by
  ext p
  have hg := (Nat.gcd_pos_of_pos_left d₂ hd₁).ne'
  simp [Nat.mem_primeFactors, Nat.dvd_gcd_iff, hd₁.ne', hd₂.ne', hg, and_assoc] <;> tauto

theorem primeFactors_lcm_eq_union (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
  ext p
  constructor
  · intro hp
    obtain ⟨hprime, hpL, _⟩ := Nat.mem_primeFactors.mp hp
    have hpProd := hpL.trans (Nat.lcm_dvd_mul d₁ d₂)
    rcases hprime.dvd_mul.mp hpProd with h₁ | h₂
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hprime, h₁, hd₁.ne'⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, h₂, hd₂.ne'⟩)
  · intro hp
    rcases Finset.mem_union.mp hp with h₁ | h₂
    · obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp h₁
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, hpd.trans (Nat.dvd_lcm_left d₁ d₂), (Nat.lcm_pos hd₁ hd₂).ne'⟩
    · obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp h₂
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, hpd.trans (Nat.dvd_lcm_right d₁ d₂), (Nat.lcm_pos hd₁ hd₂).ne'⟩

/-- Product over the disjoint first-only, second-only and common primes. -/
theorem prod_union_partition (s t : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ s \ t, f p) * (∏ p ∈ t \ s, f p) * (∏ p ∈ s ∩ t, f p) =
      ∏ p ∈ s ∪ t, f p := by
  have hU : (s \ t) ∪ t = s ∪ t := by ext p; simp <;> tauto
  have hT : (t \ s) ∪ (s ∩ t) = t := by ext p; simp <;> tauto
  have hD₁ : Disjoint (s \ t) t := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]; tauto
  have hD₂ : Disjoint (t \ s) (s ∩ t) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hProdU : (∏ p ∈ s ∪ t, f p) = (∏ p ∈ s \ t, f p) * (∏ p ∈ t, f p) := by
    rw [← hU, Finset.prod_union hD₁]
  have hProdT : (∏ p ∈ t, f p) = (∏ p ∈ t \ s, f p) * (∏ p ∈ s ∩ t, f p) := by
    calc
      (∏ p ∈ t, f p) = ∏ p ∈ (t \ s) ∪ (s ∩ t), f p :=
        congrArg (fun z : Finset ℕ ↦ ∏ p ∈ z, f p) hT.symm
      _ = _ := Finset.prod_union hD₂
  rw [hProdU, hProdT]
  ring

/-- In the compatible branch, the C factor contains one (1-1/p) for each
prime dividing the lcm, with no missing or duplicated common-prime factor. -/
theorem factorC_eq_factorA_of_compatible (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hc₁ : Nat.Coprime d₁ (delta d₂ d₁)) (hc₂ : Nat.Coprime d₂ (delta d₁ d₂)) :
    factorC d₁ d₂ = factorA (Nat.lcm d₁ d₂) := by
  have hCommon : (∏ p ∈ (Nat.gcd d₁ d₂).primeFactors,
      (1 - (Nat.gcd p (delta d₁ d₂):ℝ)/(p:ℝ) -
        (Nat.gcd p (delta d₂ d₁):ℝ)/(p:ℝ) + 1/(p:ℝ))) =
      ∏ p ∈ (Nat.gcd d₁ d₂).primeFactors, (1 - 1/(p:ℝ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpd := (Nat.mem_primeFactors.mp hp).2.1
    have hcp₂ : Nat.Coprime p (delta d₁ d₂) :=
      Nat.Coprime.of_dvd_left (hpd.trans (Nat.gcd_dvd_right d₁ d₂)) hc₂
    have hcp₁ : Nat.Coprime p (delta d₂ d₁) :=
      Nat.Coprime.of_dvd_left (hpd.trans (Nat.gcd_dvd_left d₁ d₂)) hc₁
    rw [hcp₂, hcp₁]
    norm_num <;> ring
  unfold factorC factorA
  rw [primeFactors_filter_coprime _ _ hd₂, primeFactors_filter_coprime _ _ hd₁,
    hCommon, primeFactors_gcd_eq_inter _ _ hd₁ hd₂, primeFactors_lcm_eq_union _ _ hd₁ hd₂]
  exact prod_union_partition _ _ _

/-- The reduced complementary factors are always coprime. -/
theorem delta_coprime_delta (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) :
    Nat.Coprime (delta d₁ d₂) (delta d₂ d₁) := by
  simpa only [delta, Nat.gcd_comm d₂ d₁] using
    (Nat.coprime_div_gcd_div_gcd (m := d₁) (n := d₂) (Nat.gcd_pos_of_pos_left d₂ hd₁))

/-- In the incompatible branch a common prime supplies a zero C local factor. -/
theorem factorC_eq_zero_of_not_compatible (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hc : ¬ Nat.Coprime d₁ (delta d₂ d₁) ∨ ¬ Nat.Coprime d₂ (delta d₁ d₂)) :
    factorC d₁ d₂ = 0 := by
  have hdelta := delta_coprime_delta d₁ d₂ hd₁
  have hg := (Nat.gcd_pos_of_pos_left d₂ hd₁).ne'
  unfold factorC
  suffices hzero : (∏ p ∈ (Nat.gcd d₁ d₂).primeFactors,
      (1 - (Nat.gcd p (delta d₁ d₂):ℝ)/(p:ℝ) -
        (Nat.gcd p (delta d₂ d₁):ℝ)/(p:ℝ) + 1/(p:ℝ))) = 0 by
    rw [hzero]; ring
  rcases hc with hc₁ | hc₂
  · obtain ⟨p, hp, hpd₁, hpdelta⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc₁
    have hpd₂ : p ∣ d₂ := hpdelta.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d₂ d₁))
    have hmem : p ∈ (Nat.gcd d₁ d₂).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpd₁ hpd₂, hg⟩
    have hcp : Nat.Coprime p (delta d₁ d₂) := Nat.Coprime.of_dvd_left hpdelta hdelta.symm
    apply Finset.prod_eq_zero hmem
    rw [hcp, Nat.gcd_eq_left hpdelta, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]
    norm_num <;> ring
  · obtain ⟨p, hp, hpd₂, hpdelta⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc₂
    have hpd₁ : p ∣ d₁ := hpdelta.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d₁ d₂))
    have hmem : p ∈ (Nat.gcd d₁ d₂).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpd₁ hpd₂, hg⟩
    have hcp : Nat.Coprime p (delta d₂ d₁) := Nat.Coprime.of_dvd_left hpdelta hdelta
    apply Finset.prod_eq_zero hmem
    rw [Nat.gcd_eq_left hpdelta, hcp, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]
    norm_num <;> ring

/-- Third assertion of Lemma 2.1. Compatible divisors reduce to A at their
lcm; incompatible divisors give zero on both sides of the main term. -/
theorem countC_error_le_tau (x : ℝ) (d₁ d₂ q : ℕ) (hx : 0 ≤ x) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hq : 0 < q) (h₁q : Nat.Coprime d₁ q) (h₂q : Nat.Coprime d₂ q) :
    |countC x d₁ d₂ q - x * phi q / ((Nat.lcm d₁ d₂:ℝ)*q) * factorC d₁ d₂|
      ≤ tau (d₁*q) * tau (d₂*q) := by
  have hL := Nat.lcm_pos hd₁ hd₂
  have hLq : Nat.Coprime (Nat.lcm d₁ d₂) q :=
    Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
      (Nat.coprime_mul_iff_left.mpr ⟨h₁q, h₂q⟩)
  by_cases hc₁ : Nat.Coprime d₁ (delta d₂ d₁)
  · by_cases hc₂ : Nat.Coprime d₂ (delta d₁ d₂)
    · rw [countC_eq_countA_of_compatible _ _ _ _ hd₁ hd₂ hc₁ hc₂,
        factorC_eq_factorA_of_compatible _ _ hd₁ hd₂ hc₁ hc₂]
      exact (countA_error_le_tau x (Nat.lcm d₁ d₂) q hx hL hq hLq).trans
        (Paper.tau_lcm_mul_le d₁ d₂ q hd₁ hd₂ hq)
    · rw [countC_eq_zero_of_not_compatible _ _ _ _ hd₁ hd₂ (Or.inr hc₂),
        factorC_eq_zero_of_not_compatible _ _ hd₁ hd₂ (Or.inr hc₂)]
      simp only [mul_zero, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [countC_eq_zero_of_not_compatible _ _ _ _ hd₁ hd₂ (Or.inl hc₁),
      factorC_eq_zero_of_not_compatible _ _ hd₁ hd₂ (Or.inl hc₁)]
    simp only [mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The third conjunct of the source-facing Lemma 2.1 target. -/
theorem third_counting_estimate :
    ∃ K > (0:ℝ), ∀ (x : ℝ) (d₁ d₂ q : ℕ), 1 < x → 0 < d₁ → 0 < d₂ → 0 < q →
      Nat.Coprime d₁ q → Nat.Coprime d₂ q →
      |countC x d₁ d₂ q - x * phi q / ((Nat.lcm d₁ d₂:ℝ)*q) * factorC d₁ d₂|
        ≤ K * tau (d₁*q) * tau (d₂*q) := by
  refine ⟨1, by norm_num, ?_⟩
  intro x d₁ d₂ q hx hd₁ hd₂ hq h₁q h₂q
  simpa only [one_mul] using countC_error_le_tau x d₁ d₂ q
    (le_trans (by norm_num : (0:ℝ) ≤ 1) hx.le) hd₁ hd₂ hq h₁q h₂q

/-- Complete source-facing Lemma 2.1: all three counting estimates.
Each of the three absolute constants can be taken to be 1. -/
theorem lemma21 : Paper.entry17 :=
  ⟨first_counting_estimate, second_counting_estimate, third_counting_estimate⟩

end Counting
end Paper
