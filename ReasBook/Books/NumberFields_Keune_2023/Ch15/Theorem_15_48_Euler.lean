/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_46
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain Filter Topology
namespace NumberField.Modulus.NFDensity
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

abbrev EulerPrime (K : Type u) [Field K] [NumberField K] :=
  {p : (Ideal (𝓞 K))⁰ // (p.val : Ideal (𝓞 K)).IsMaximal}

variable (χ : DirichletChar K M)

set_option maxHeartbeats 1800000 in
lemma euler_norm (p : EulerPrime K) {s t : ℝ} (ht : 1 ≤ t) (hs : t ≤ s) :
    ‖Ideal.characterPrimeTerm (dirichletCharCoeff M χ) (s:ℂ) p‖ ≤
      (Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℝ)^(-t) ∧
      (Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℝ)^(-t) ≤ 1 / 2 := by
  let N := Ideal.absNorm (p.val : Ideal (𝓞 K))
  have h0 : N ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp p.1.2)
  have h1 : N ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr p.2.ne_top
  have h2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hN : (1:ℝ) ≤ (N:ℝ) := by linarith
  constructor
  · apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hs))
    have hb : ‖dirichletCharCoeff M χ p.val‖ ≤ 1 := by
      rcases (ideal_char M χ).2 p.val with h|h <;> simp [h]
    change ‖dirichletCharCoeff M χ p.val / (N:ℂ)^(s:ℂ)‖ ≤ _
    rw [norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0),Complex.ofReal_re,
      Real.rpow_neg (Nat.cast_nonneg _),← one_div]
    exact div_le_div_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · refine (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ht)).trans ?_
    rw [Real.rpow_neg_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2

set_option maxHeartbeats 1800000 in
lemma elog_continuous : ContinuousOn (fun s : ℝ =>
    Ideal.idealCharacterEulerLog (dirichletCharCoeff M χ) (s:ℂ)) (Set.Ioi 1) := by
  intro s hs
  obtain ⟨t,ht,hts⟩ := exists_between (show 1 < s from hs)
  let z (p : EulerPrime K) (r : ℝ) :=
    Ideal.characterPrimeTerm (dirichletCharCoeff M χ) (r:ℂ) p
  let f (p : EulerPrime K) (r : ℝ) := -Complex.log (1 - z p r)
  let g (p : EulerPrime K) := (Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℝ)^(-t)
  have hg : Summable g := ((summable_inverse_absNorm_rpow K ht).subtype _).subtype _
  have hp (p : EulerPrime K) (r : ℝ) (hr : r ∈ Set.Ioi t) : ‖z p r‖ ≤ 1/2 :=
    (euler_norm M χ p ht.le (le_of_lt hr)).1.trans (euler_norm M χ p ht.le (le_of_lt hr)).2
  have hf (p : EulerPrime K) : ContinuousOn (f p) (Set.Ioi t) := by
    have h0 : Ideal.absNorm (p.val : Ideal (𝓞 K)) ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp p.1.2)
    have hne : (Ideal.absNorm (p.val : Ideal (𝓞 K)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hcont : Continuous (z p) := continuous_const.div
      (continuous_iff_continuousAt.mpr fun r =>
        (continuousAt_const_cpow hne).comp Complex.continuous_ofReal.continuousAt)
      (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hne))
    intro r hr
    have hh : 1 - z p r ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      rw [Complex.sub_re,Complex.one_re]
      linarith [Complex.re_le_norm (z p r),hp p r hr]
    have hc : ContinuousAt (fun x => 1 - z p x) r :=
      continuousAt_const.sub hcont.continuousAt
    exact (hc.clog hh).neg.continuousWithinAt
  have hc : ContinuousOn (fun r => ∑' p, f p r) (Set.Ioi t) := by
    apply continuousOn_tsum hf (hg.mul_left (3/2))
    intro p r hr
    change ‖-Complex.log (1 - z p r)‖ ≤ _
    rw [norm_neg,sub_eq_add_neg]
    apply (Complex.norm_log_one_add_half_le_self (z := -z p r) (by rw [norm_neg];exact hp p r hr)).trans
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left (euler_norm M χ p ht.le (le_of_lt hr)).1 (by norm_num)
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds hts)).continuousWithinAt

end NumberField.Modulus.NFDensity
