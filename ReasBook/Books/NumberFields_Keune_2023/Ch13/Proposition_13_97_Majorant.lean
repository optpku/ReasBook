/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Finite
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_DirichletLSeries
public import NumberFields_Keune_2023.Ch8.Proposition_8_80

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

lemma norm_char (χ : DirichletChar K M) (x : M.RayClassGroup) : ‖(χ x : ℂ)‖ = 1 := by
  letI : Finite M.RayClassGroup := finite_ray M
  apply Complex.norm_eq_one_of_pow_eq_one (n := orderOf x) _ (orderOf_pos x).ne'
  change ((_root_.Units.coeHom ℂ).comp χ x) ^ orderOf x = 1
  rw [← map_pow, pow_orderOf_eq_one, map_one]

open scoped Classical in
lemma bound (χ : DirichletChar K M) (a : (Ideal (𝓞 K))⁰) : ‖dirichletCharCoeff M χ a‖ ≤ 1 := by
  unfold dirichletCharCoeff
  split
  · exact (norm_char M χ _).le
  · simp

set_option maxHeartbeats 1300000 in
lemma weighted (c : (Ideal (𝓞 K))⁰ → ℂ) (h : ∀ a, ‖c a‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun a : (Ideal (𝓞 K))⁰ ↦ c a / (Ideal.absNorm (a : Ideal (𝓞 K)) : ℂ) ^ s) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun a ↦ norm_nonneg _) ?_
    ((summable_inverse_absNorm_rpow K hs).subtype (↑((Ideal (𝓞 K))⁰) : Set (Ideal (𝓞 K))))
  intro a
  have ha : Ideal.absNorm a.val ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp a.2)
  change _ ≤ (Ideal.absNorm a.val : ℝ) ^ (-s.re)
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero ha), Real.rpow_neg (Nat.cast_nonneg _)]
  simpa [one_div] using div_le_div_of_nonneg_right (h a) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end NumberField.Modulus.NFRay
