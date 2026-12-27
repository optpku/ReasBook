/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Remark_13_45_IdealValue
public import Mathlib.Analysis.Complex.Basic
public import NumberFields_Keune_2023.Ch8.Proposition_8_80
public import NumberFields_Keune_2023.Ch8.Theorem_8_70
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import NumberFields_Keune_2023.Ch8.Notation_8_81_AsymptoticBound
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Proposition 8.31 · Keune, *Number Fields* -/

@[expose] public section

open Filter
open scoped NumberField nonZeroDivisors Topology

namespace NumberField.Ideal

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The prime summands in the Euler product for an ideal character. -/
noncomputable def characterPrimeTerm (χ : (Ideal (𝓞 K))⁰ → ℂ) (s : ℂ)
    (p : {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal}) : ℂ :=
  χ p.val / ((Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℂ) ^ s)

private theorem idealCharacterDiv_norm_le
    (χ : (Ideal (𝓞 K))⁰ → ℂ) (hχ : IsIdealCharacter χ)
    (s : ℂ) (a : (Ideal (𝓞 K))⁰) :
    ‖χ a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)‖ ≤
      (Ideal.absNorm (a : Ideal (𝓞 K)) : ℝ) ^ (-s.re) := by
  have ha : (0 : ℕ) < Ideal.absNorm (a : Ideal (𝓞 K)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp a.2))
  have hχa : ‖χ a‖ ≤ 1 := by
    rcases hχ.2 a with h | h <;> simp [h]
  rw [norm_div, Complex.norm_natCast_cpow_of_pos ha, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [← one_div]
  exact div_le_div_of_nonneg_right hχa (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem primeTermNorm_le_norm_inv
    (χ : (Ideal (𝓞 K))⁰ → ℂ) (hχ : IsIdealCharacter χ)
    (s : ℂ) (hs : 1 < s.re)
    (p : {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal}) :
    ‖characterPrimeTerm χ s p‖ ≤ (Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℝ)⁻¹ := by
  have h0 : Ideal.absNorm (p.val : Ideal (𝓞 K)) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp p.1.2)
  have h1 : Ideal.absNorm (p.val : Ideal (𝓞 K)) ≠ 1 :=
    Ideal.absNorm_eq_one_iff.not.mpr p.2.ne_top
  have hn : (1 : ℝ) ≤ Ideal.absNorm (p.val : Ideal (𝓞 K)) :=
    Nat.one_le_cast.mpr (by omega)
  refine (idealCharacterDiv_norm_le χ hχ s p.1).trans ?_
  simpa only [Real.rpow_neg_one] using
    Real.rpow_le_rpow_of_exponent_le hn (show -s.re ≤ (-1 : ℝ) by linarith)

private theorem primeTermNorm_le_half
    (χ : (Ideal (𝓞 K))⁰ → ℂ) (hχ : IsIdealCharacter χ)
    (s : ℂ) (hs : 1 < s.re)
    (p : {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal}) :
    ‖characterPrimeTerm χ s p‖ ≤ 1 / 2 := by
  have h0 : Ideal.absNorm (p.val : Ideal (𝓞 K)) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp p.1.2)
  have h1 : Ideal.absNorm (p.val : Ideal (𝓞 K)) ≠ 1 :=
    Ideal.absNorm_eq_one_iff.not.mpr p.2.ne_top
  have hn : (2 : ℝ) ≤ Ideal.absNorm (p.val : Ideal (𝓞 K)) := by
    exact_mod_cast (show 2 ≤ Ideal.absNorm (p.val : Ideal (𝓞 K)) by omega)
  exact (primeTermNorm_le_norm_inv χ hχ s hs p).trans
    (by simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hn)

/-- Both ideal and prime series converge absolutely on Re(s) > 1, where the
ideal series equals its Euler product. -/
theorem idealCharacter_series_eulerProduct
    (χ : (Ideal (𝓞 K))⁰ → ℂ) (hχ : IsIdealCharacter χ) (hχ₁ : χ 1 = 1)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun a : (Ideal (𝓞 K))⁰ ↦
      ‖χ a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)‖) ∧
      Summable (fun p ↦ ‖characterPrimeTerm χ s p‖) ∧
      (∑' a : (Ideal (𝓞 K))⁰, χ a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)) =
        ∏' p, (1 - characterPrimeTerm χ s p)⁻¹ := by
  have hsum : Summable (fun a : (Ideal (𝓞 K))⁰ ↦
      ‖χ a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s)‖) :=
    ((NumberField.summable_inverse_absNorm_rpow K hs).subtype _).of_nonneg_of_le
      (fun _ => norm_nonneg _) (idealCharacterDiv_norm_le χ hχ s)
  have hPSum : Summable (fun p ↦ ‖characterPrimeTerm χ s p‖) := hsum.subtype _
  refine ⟨hsum, hPSum, ?_⟩
  have hmul : IsMultiplicativeOfComaximal χ := by
    intro a b _
    exact hχ.1 a b
  rw [dirichletSeriesOfIdeal_eq_eulerProduct χ hmul s hsum]
  congr 1
  funext p
  have hpow (a : (Ideal (𝓞 K))⁰) (n : ℕ) : χ (a ^ n) = χ a ^ n := by
    induction n with
    | zero => simpa using hχ₁
    | succ n ih => rw [pow_succ, pow_succ, hχ.1, ih]
  simp_rw [hpow, Complex.cpow_nat_mul, ← div_pow]
  exact tsum_geometric_of_norm_lt_one
    ((primeTermNorm_le_half χ hχ s hs p).trans_lt (by norm_num))

noncomputable def idealCharacterEulerLog
    (χ : (Ideal (𝓞 K))⁰ → ℂ) (s : ℂ) : ℂ :=
  ∑' p, -Complex.log (1 - characterPrimeTerm χ s p)

/-- The branch defined by the Euler factors exponentiates to the ideal series. -/
theorem exp_idealCharacterEulerLog
    (χ : (Ideal (𝓞 K))⁰ → ℂ) (hχ : IsIdealCharacter χ) (hχ₁ : χ 1 = 1)
    (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (idealCharacterEulerLog χ s) =
      ∑' a : (Ideal (𝓞 K))⁰, χ a / ((Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s) := by
  have hs' := idealCharacter_series_eulerProduct χ hχ hχ₁ s hs
  have hlog : Summable (fun p => -Complex.log (1 - characterPrimeTerm χ s p)) := by
    simpa only [sub_eq_add_neg] using
      (Complex.summable_log_one_add_of_summable hs'.2.1.of_norm.neg).neg
  have hf : HasProd (fun p => (1 - characterPrimeTerm χ s p)⁻¹)
      (Complex.exp (idealCharacterEulerLog χ s)) := by
    apply hlog.hasSum.cexp.congr_fun
    intro p
    have hp := (primeTermNorm_le_half χ hχ s hs p).trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
    have hn : 1 - characterPrimeTerm χ s p ≠ 0 := by
      intro h
      have hh : characterPrimeTerm χ s p = 1 := (sub_eq_zero.mp h).symm
      simp [hh] at hp
    simp [Complex.exp_neg, Complex.exp_log hn]
  exact hf.tprod_eq.symm.trans hs'.2.2.symm

/-- The sum of terms of order two and higher in the logarithmic Euler factors
is bounded as s approaches 1 from the right half-plane. -/
theorem idealCharacter_log_boundedDifference
    (χ : (Ideal (𝓞 K))⁰ → ℂ) (hχ : IsIdealCharacter χ) (hχ₁ : χ 1 = 1) :
    Asymptotics.IsBoundedDifferenceNear (𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ))
      (idealCharacterEulerLog χ)
      (fun s ↦ ∑' p, characterPrimeTerm χ s p) := by
  let g (p : {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal}) : ℝ :=
    (Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℝ) ^ (-2 : ℝ)
  have hg : Summable g :=
    ((NumberField.summable_inverse_absNorm_rpow K (by norm_num : 1 < (2 : ℝ))).subtype _).subtype _
  unfold Asymptotics.IsBoundedDifferenceNear
  refine Asymptotics.IsBigO.of_bound (∑' p, g p) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 1 < s.re at hs
  let z := characterPrimeTerm χ s
  have hz : Summable z := (idealCharacter_series_eulerProduct χ hχ hχ₁ s hs).2.1.of_norm
  have hlog : Summable (fun p => -Complex.log (1 - z p)) := by
    simpa only [sub_eq_add_neg] using (Complex.summable_log_one_add_of_summable hz.neg).neg
  have hpt (p : {p : (Ideal (𝓞 K))⁰ // (p : Ideal (𝓞 K)).IsMaximal}) :
      ‖-Complex.log (1 - z p) - z p‖ ≤ g p := by
    have hp : ‖z p‖ ≤ 1 / 2 := primeTermNorm_le_half χ hχ s hs p
    have hp' := hp.trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
    have hli : Complex.log (1 - z p)⁻¹ = -Complex.log (1 - z p) :=
      Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (by
        rw [sub_eq_add_neg]
        exact Complex.mem_slitPlane_of_norm_lt_one (z := -z p) (by simpa using hp')))
    have hinv : (1 - ‖z p‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - ‖z p‖)]
      linarith
    calc
      _ ≤ ‖z p‖ ^ 2 * (1 - ‖z p‖)⁻¹ / 2 := by
        simpa only [hli] using Complex.norm_log_one_sub_inv_sub_self_le hp'
      _ ≤ ‖z p‖ ^ 2 := by
        calc
          _ ≤ ‖z p‖ ^ 2 * 2 / 2 := by gcongr
          _ = _ := by ring
      _ ≤ g p := by
        dsimp [g]
        rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, ← inv_pow]
        gcongr
        exact primeTermNorm_le_norm_inv χ hχ s hs p
  have hnorm : Summable (fun p => ‖-Complex.log (1 - z p) - z p‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  simp only [Pi.sub_apply, norm_one, mul_one, idealCharacterEulerLog]
  change ‖(∑' p, -Complex.log (1 - z p)) - ∑' p, z p‖ ≤ _
  rw [← hlog.tsum_sub hz]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hpt hg)

end NumberField.Ideal
