/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_2
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Example_2_1_3_TupleGCD
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Example_2_1_3_TupleLCM
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Source-facing multiplicativity proofs. No analytical conclusion is assumed. -/
open Finset
namespace MultiplicativeTuple

private theorem coordinate_dvd_product {r : ℕ} (a : Fin r → ℕ) (i : Fin r) :
    a i ∣ ∏ j, a j := Finset.dvd_prod_of_mem a (Finset.mem_univ i)

/-- The lcm of coordinate products splits when the total coordinate products
are coprime. No positivity assumption is needed for this algebraic lemma. -/
theorem lcm_coordinatewise_mul {r : ℕ} (a b : Fin r → ℕ)
    (hc : Nat.Coprime (∏ i, a i) (∏ i, b i)) :
    Finset.univ.lcm (coordinatewiseMul a b) =
      Finset.univ.lcm a * Finset.univ.lcm b := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    exact Nat.mul_dvd_mul (Finset.dvd_lcm hi) (Finset.dvd_lcm hi)
  · have ha : Finset.univ.lcm a ∣ ∏ i, a i :=
      Finset.lcm_dvd (fun i _ ↦ coordinate_dvd_product a i)
    have hb : Finset.univ.lcm b ∣ ∏ i, b i :=
      Finset.lcm_dvd (fun i _ ↦ coordinate_dvd_product b i)
    have hcop : Nat.Coprime (Finset.univ.lcm a) (Finset.univ.lcm b) :=
      (hc.coprime_dvd_left ha).coprime_dvd_right hb
    apply hcop.mul_dvd_of_dvd_of_dvd
    · apply Finset.lcm_dvd
      intro i hi
      exact (Nat.dvd_mul_right (a i) (b i)).trans (Finset.dvd_lcm hi)
    · apply Finset.lcm_dvd
      intro i hi
      exact (Nat.dvd_mul_left (b i) (a i)).trans (Finset.dvd_lcm hi)

/-- The gcd of coordinate products splits under the source global coprimality
condition. Nonempty arity is necessary: the empty gcd is zero. -/
theorem gcd_coordinatewise_mul {r : ℕ} (hr : 1 ≤ r) (a b : Fin r → ℕ)
    (hc : Nat.Coprime (∏ i, a i) (∏ i, b i)) :
    Finset.univ.gcd (coordinatewiseMul a b) =
      Finset.univ.gcd a * Finset.univ.gcd b := by
  let d := Finset.univ.gcd (coordinatewiseMul a b)
  have hi0 : (⟨0, hr⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
  have hd : d ∣ (∏ i, a i) * ∏ i, b i :=
    (Finset.gcd_dvd hi0).trans
      (Nat.mul_dvd_mul (coordinate_dvd_product a _) (coordinate_dvd_product b _))
  have hsplit : Nat.gcd d (∏ i, a i) * Nat.gcd d (∏ i, b i) = d :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hd
  apply Nat.dvd_antisymm
  · change d ∣ _
    rw [← hsplit]
    apply Nat.mul_dvd_mul
    · apply Finset.dvd_gcd
      intro i hi
      have hp : Nat.Coprime (Nat.gcd d (∏ j, a j)) (b i) :=
        (hc.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
          (coordinate_dvd_product b i)
      exact hp.dvd_of_dvd_mul_right
        ((Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd hi))
    · apply Finset.dvd_gcd
      intro i hi
      have hp : Nat.Coprime (Nat.gcd d (∏ j, b j)) (a i) :=
        (hc.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
          (coordinate_dvd_product a i)
      exact hp.dvd_of_dvd_mul_left
        ((Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd hi))
  · apply Finset.dvd_gcd
    intro i hi
    exact Nat.mul_dvd_mul (Finset.gcd_dvd hi) (Finset.gcd_dvd hi)

/-- Example 2.1.3: actual proof of multivariate gcd multiplicativity. -/
theorem source_tupleGCD_isMultiplicative {r : ℕ} (hr : 1 ≤ r) :
    IsMultiplicative (tupleGCD r) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine ⟨⟨tupleOne r, by simp [PositiveTuple], ?_⟩, ?_⟩
  · have h1 : Finset.univ.gcd (tupleOne r) = (1 : ℕ) := by
      change Finset.univ.gcd (fun _ : Fin r ↦ (1 : ℕ)) = 1
      rw [Finset.gcd_eq_gcd_image, Finset.image_const Finset.univ_nonempty]
      simp
    change ((Finset.univ.gcd (tupleOne r) : ℕ) : ℂ) ≠ 0
    rw [h1]
    simpa only [Nat.cast_one] using (one_ne_zero : (1 : ℂ) ≠ 0)
  · intro a b ha hb hc
    simp only [tupleGCD, gcd_coordinatewise_mul hr a b hc, Nat.cast_mul]

/-- Example 2.1.3: actual proof of multivariate lcm multiplicativity. -/
theorem source_tupleLCM_isMultiplicative {r : ℕ} (hr : 1 ≤ r) :
    IsMultiplicative (tupleLCM r) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine ⟨⟨tupleOne r, by simp [PositiveTuple], ?_⟩, ?_⟩
  · have h1 : Finset.univ.lcm (tupleOne r) = (1 : ℕ) := by
      change Finset.univ.lcm (fun _ : Fin r ↦ (1 : ℕ)) = 1
      rw [Finset.lcm_eq_lcm_image, Finset.image_const Finset.univ_nonempty]
      simp
    change ((Finset.univ.lcm (tupleOne r) : ℕ) : ℂ) ≠ 0
    rw [h1]
    simpa only [Nat.cast_one] using (one_ne_zero : (1 : ℂ) ≠ 0)
  · intro a b ha hb hc
    simp only [tupleLCM, lcm_coordinatewise_mul a b hc, Nat.cast_mul]

/-- The value at one follows from nonvanishing on the positive domain, including
zero arity. The source uses positive arity; this helper avoids an artificial restriction. -/
private theorem source_map_one {r : ℕ} {f : (Fin r → ℕ) → ℂ}
    (hf : IsMultiplicative f) : f (tupleOne r) = 1 := by
  obtain ⟨n, hn, hne⟩ := hf.1
  have h := hf.2 n (tupleOne r) hn (by simp [PositiveTuple]) (by simp)
  have heq : coordinatewiseMul n (tupleOne r) = n := by ext i; simp
  rw [heq] at h
  exact mul_left_cancel₀ hne (h.symm.trans (mul_one (f n)).symm)

/-- Definition 2.1.1: positive-domain multiplicative functions are determined
by their common-prime exponent tuples. The induction removes the entire p-part
from every coordinate, so the complementary total product strictly decreases. -/
theorem source_primePower_determination {r : ℕ}
    (f g : (Fin r → ℕ) → ℂ) (hf : IsMultiplicative f) (hg : IsMultiplicative g)
    (hprime : ∀ p, p.Prime → ∀ k : Fin r → ℕ,
      f (primeTuple p k) = g (primeTuple p k)) :
    ∀ n, PositiveTuple n → f n = g n := by
  have main : ∀ N : ℕ, ∀ n : Fin r → ℕ, PositiveTuple n →
      (∏ i, n i) = N → f n = g n := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro n hn hN
      by_cases hN1 : N = 1
      · have hn1 : n = tupleOne r := by
          exact
            (Fintype.prod_eq_one_iff_of_one_le hn).mp (hN.trans hN1)
        rw [hn1, source_map_one hf, source_map_one hg]
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hN1
      let a : Fin r → ℕ := fun i ↦ p ^ (n i).factorization p
      let b : Fin r → ℕ := fun i ↦ n i / (p ^ (n i).factorization p)
      have ha : PositiveTuple a := fun i ↦
        Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have hb : PositiveTuple b := fun i ↦
        Nat.ordCompl_pos p (Nat.ne_zero_of_lt (hn i))
      have hab : coordinatewiseMul a b = n := by
        ext i
        exact Nat.ordProj_mul_ordCompl_eq_self (n i) p
      have hprod : (∏ i, a i) * (∏ i, b i) = N := by
        rw [← Finset.prod_mul_distrib]
        exact (congrArg (fun z : Fin r → ℕ ↦ ∏ i, z i) hab).trans hN
      have hpb : Nat.Coprime p (∏ i, b i) :=
        Nat.coprime_fintype_prod_right_iff.mpr fun i ↦
          Nat.coprime_ordCompl hp (Nat.ne_zero_of_lt (hn i))
      have hcop : Nat.Coprime (∏ i, a i) (∏ i, b i) :=
        Nat.coprime_fintype_prod_left_iff.mpr fun i ↦
          hpb.pow_left ((n i).factorization p)
      have hpa : p ∣ ∏ i, a i :=
        hpb.dvd_of_dvd_mul_right (hprod.symm ▸ hpdvd)
      have hapos : 0 < ∏ i, a i := lt_of_lt_of_le Nat.zero_lt_one (prod_pos_of_pos ha)
      have hbpos : 0 < ∏ i, b i := lt_of_lt_of_le Nat.zero_lt_one (prod_pos_of_pos hb)
      have hagt : 1 < ∏ i, a i := hp.one_lt.trans_le (Nat.le_of_dvd hapos hpa)
      have hblt : (∏ i, b i) < N := by
        rw [← hprod]
        simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right hagt hbpos)
      have hfa : f a = g a := hprime p hp (fun i ↦ (n i).factorization p)
      have hfb : f b = g b := ih (∏ i, b i) hblt b hb rfl
      rw [← hab, hf.2 a b ha hb hcop, hg.2 a b ha hb hcop, hfa, hfb]
  intro n hn
  exact main (∏ i, n i) n hn rfl

/-- Absolute value of the source prime-local summand, without assuming an
Euler product or any convergence conclusion. -/
theorem source_norm_primePowerSummand {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) {p : ℕ} (hp : p.Prime) (ν : Fin r → ℕ) :
    ‖primePowerSummand f s p ν‖ = primePowerAbsSummand f s p ν := by
  have hterm (i : Fin r) :
      ‖((p : ℂ) ^ (ν i : ℂ)) ^ s i‖ =
        (p : ℝ) ^ ((ν i : ℝ) * (s i).re) := by
    rw [Complex.cpow_natCast, ← Nat.cast_pow,
      Complex.norm_natCast_cpow_of_pos (pow_pos hp.pos (ν i)), Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  have hden : ‖∏ i, ((p : ℂ) ^ (ν i : ℂ)) ^ s i‖ = (p : ℝ) ^ coordExp s ν := by
    rw [norm_prod]
    simp_rw [hterm]
    exact (Real.rpow_sum_of_pos (Nat.cast_pos.mpr hp.pos)
      (fun i : Fin r ↦ (ν i : ℝ) * (s i).re) Finset.univ).symm
  unfold primePowerSummand primePowerAbsSummand
  rw [norm_div, hden]

/-- Separating the zero-exponent term is legitimate once local summability and
normalization are actually supplied. These conditions were omitted by the old
cloud helper. -/
theorem source_localFactor_split {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) (hf0 : f (tupleOne r) = 1)
    (hsum : Summable (primePowerSummand f s p)) :
    localDirichletFactor f s p =
      1 + ∑' ν, if (∑ i, ν i) = 0 then 0 else primePowerSummand f s p ν := by
  have hz (ν : Fin r → ℕ) : (∑ i, ν i) = 0 ↔ ν = 0 := by
    constructor
    · intro h
      ext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Nat.zero_le (ν j))).mp h i
        (Finset.mem_univ i)
    · intro h
      simp [h]
  have hzero : primePowerSummand f s p (0 : Fin r → ℕ) = 1 := by
    simpa [primePowerSummand] using! hf0
  unfold localDirichletFactor
  rw [hsum.tsum_eq_add_tsum_ite (0 : Fin r → ℕ), hzero]
  congr 1
  apply tsum_congr
  intro ν
  simp only [hz]

/-- Exact owner-interface wrapper for Definition 2.1.1's determination claim. -/
theorem source_primePowerDeterminationStatement (r : ℕ) :
    PrimePowerDeterminationStatement r := source_primePower_determination

/-- Exact owner-interface wrapper for the gcd example. -/
theorem source_tupleGCDMultiplicativeStatement (r : ℕ) :
    tupleGCDMultiplicativeStatement r := fun hr ↦ source_tupleGCD_isMultiplicative hr

/-- Exact owner-interface wrapper for the lcm example. -/
theorem source_tupleLCMMultiplicativeStatement (r : ℕ) :
    tupleLCMMultiplicativeStatement r := fun hr ↦ source_tupleLCM_isMultiplicative hr

end MultiplicativeTuple
