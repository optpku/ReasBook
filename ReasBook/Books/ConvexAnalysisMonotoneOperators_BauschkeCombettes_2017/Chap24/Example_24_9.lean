/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap08.Example_8_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Example_14_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_8

open scoped InnerProductSpace

universe u

namespace ERealFunction

noncomputable section

section Basic

variable {H : Type u} [NormedAddCommGroup H]

/-- The generalized Huber function with threshold `ρ ∈ ℝ_{++}` is the radial lift
`x ↦ huberFunction ρ ‖x‖`. -/
noncomputable abbrev generalized_huber_function (ρ : PosReal) :
    H → Set.Ioi (⊥ : EReal) :=
  (huberFunction ρ ∘ (norm : H → ℝ)).toEReal

/-- Evaluating the generalized Huber function recovers the radial piecewise formula from
Example 24.9. -/
@[simp] theorem generalized_huber_function_apply (ρ : PosReal) (x : H) :
    (generalized_huber_function ρ x : EReal) =
      if (ρ : ℝ) < ‖x‖ then
        (((ρ : ℝ) * ‖x‖ - (ρ : ℝ) ^ 2 / 2 : ℝ) : EReal)
      else
        (((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  by_cases hx : (ρ : ℝ) < ‖x‖
  · have hx' : (ρ : ℝ) < |‖x‖| := by
      simpa [abs_of_nonneg (norm_nonneg x)] using hx
    simp [generalized_huber_function, Function.comp_def, hx, huberFunction_eq_of_lt ρ hx']
  · have hx' : |‖x‖| ≤ (ρ : ℝ) := by
      simpa [abs_of_nonneg (norm_nonneg x)] using le_of_not_gt hx
    simp [generalized_huber_function, Function.comp_def, hx, huberFunction_eq_of_le ρ hx']

end Basic

section Moreau

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The generalized Huber function is the unit Moreau envelope of the scaled norm kernel
`scaledNormKernelOfPos ρ`. -/
theorem generalized_huber_function_asEReal_eq_moreauEnvelope_scaledNorm (ρ : PosReal) :
    (generalized_huber_function ρ).asEReal =
      {}^[⟨(1 : ℝ), Set.mem_Ioi.2 zero_lt_one⟩]
        ((scaledNormKernelOfPos ρ : H → Set.Ioi (⊥ : EReal))) := by
  symm
  simpa [generalized_huber_function, Function.comp_def] using
    (moreauEnvelope_scaledNorm_eq_huberFunction_comp_norm ρ :
      {}^[⟨(1 : ℝ), Set.mem_Ioi.2 zero_lt_one⟩]
          ((scaledNormKernelOfPos ρ : H → Set.Ioi (⊥ : EReal))) =
        (huberFunction ρ ∘ (norm : H → ℝ)).toEReal.asEReal)

end Moreau

section Proximity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Helper for Example 24.9: the scalar Huber function is nondecreasing on `[0,+∞[`. -/
private theorem huberFunction_le_of_le (ρ : PosReal) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    huberFunction ρ s ≤ huberFunction ρ t := by
  have hρ : 0 < (ρ : ℝ) := ρ.2
  have ht : 0 ≤ t := hs.trans hst
  by_cases hsρ : (ρ : ℝ) < s
  · rw [huberFunction_eq_of_lt ρ (by rwa [abs_of_nonneg hs]),
      huberFunction_eq_of_lt ρ (by rw [abs_of_nonneg ht]; exact hsρ.trans_le hst),
      abs_of_nonneg hs, abs_of_nonneg ht]
    nlinarith
  · have hsρ' : s ≤ (ρ : ℝ) := not_lt.1 hsρ
    rw [huberFunction_eq_of_le ρ (by rwa [abs_of_nonneg hs]), abs_of_nonneg hs]
    by_cases htρ : (ρ : ℝ) < t
    · rw [huberFunction_eq_of_lt ρ (by rwa [abs_of_nonneg ht]), abs_of_nonneg ht]
      nlinarith
    · rw [huberFunction_eq_of_le ρ (by rw [abs_of_nonneg ht]; exact not_lt.1 htρ),
        abs_of_nonneg ht]
      nlinarith

/-- The generalized Huber function belongs to `Γ₀(H)`. -/
theorem generalized_huber_function_mem_gammaZero (ρ : PosReal) :
    generalized_huber_function ρ ∈ Γ₀(H) := by
  -- Example 8.44: the scalar Huber function is convex and continuous.
  obtain ⟨hconv, hcont⟩ : _root_.ConvexOn ℝ Set.univ (huberFunction ρ) ∧
      Continuous (huberFunction ρ) := huberFunction_convexOn_univ_and_continuous ρ
  refine real_toEReal_mem_gammaZero_of_continuous_convexOn_univ _ (hcont.comp continuous_norm) ?_
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (huberFunction_le_of_le ρ (norm_nonneg _) hnorm).trans
    (hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

omit [CompleteSpace H] in
/-- Helper for Example 24.9: every `g` with `‖g‖ ≤ ρ` gives an affine minorant of the generalized
Huber function. -/
private theorem inner_sub_half_norm_sq_le_huberFunction_norm (ρ : PosReal) {g : H}
    (hg : ‖g‖ ≤ (ρ : ℝ)) (y : H) :
    ⟪y, g⟫_ℝ - ‖g‖ ^ 2 / 2 ≤ huberFunction ρ ‖y‖ := by
  have hinner := real_inner_le_norm y g
  by_cases hy : (ρ : ℝ) < ‖y‖
  · rw [huberFunction_eq_of_lt ρ (by rwa [abs_norm]), abs_norm]
    nlinarith [mul_nonneg (sub_nonneg.2 hg) (by linarith : 0 ≤ 2 * ‖y‖ - (ρ : ℝ) - ‖g‖)]
  · rw [huberFunction_eq_of_le ρ (by rw [abs_norm]; exact not_lt.1 hy), abs_norm]
    nlinarith [sq_nonneg (‖y‖ - ‖g‖)]

/-- Helper for Example 24.9: `p` is the proximal point of `γ f` at `x` as soon as `x - p = γ g` for
a vector `g` in the ball of radius `ρ` whose affine minorant is exact at `p`. -/
private theorem eq_prox_generalized_huber_of_exact_minorant (ρ γ : PosReal) {x p g : H}
    (hx : x - p = (γ : ℝ) • g) (hg : ‖g‖ ≤ (ρ : ℝ))
    (hp : huberFunction ρ ‖p‖ = ⟪p, g⟫_ℝ - ‖g‖ ^ 2 / 2) :
    p = Prox[γ, generalized_huber_function ρ, generalized_huber_function_mem_gammaZero ρ] x := by
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (smul_mem_gammaZero _ (generalized_huber_function_mem_gammaZero ρ) γ) x p).2 ?_
  rw [mem_subdifferential_iff]
  intro y
  change ((⟪y - p, x - p⟫_ℝ : ℝ) : EReal) +
      ((γ : ℝ) : EReal) * ((huberFunction ρ ‖p‖ : ℝ) : EReal) ≤
    ((γ : ℝ) : EReal) * ((huberFunction ρ ‖y‖ : ℝ) : EReal)
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, hx,
    real_inner_smul_right, hp, inner_sub_left, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ γ.2.le
  linarith [inner_sub_half_norm_sq_le_huberFunction_norm ρ hg y]

/-- Example 24.9: if `f` is the generalized Huber function with threshold `ρ ∈ ℝ_{++}`, then
for every `x ∈ H`,
`Prox_(γ f) x = (1 - γρ / ‖x‖) x` when `‖x‖ > (γ + 1)ρ`, while
`Prox_(γ f) x = (γ + 1)⁻¹ x` when `‖x‖ ≤ (γ + 1)ρ`. -/
theorem prox_generalized_huber_function_eq_piecewise
    (ρ γ : PosReal) (x : H) :
    Prox[γ, generalized_huber_function ρ, generalized_huber_function_mem_gammaZero ρ] x =
      if ((γ : ℝ) + 1) * (ρ : ℝ) < ‖x‖ then
        (1 - ((γ : ℝ) * (ρ : ℝ)) / ‖x‖) • x
      else
        ((γ : ℝ) + 1)⁻¹ • x := by
  have hρ : 0 < (ρ : ℝ) := ρ.2
  have hγ : 0 < (γ : ℝ) := γ.2
  symm
  split_ifs with hx
  · -- Outer branch: the subgradient is `ρ x / ‖x‖`.
    have hxρ : (ρ : ℝ) + (γ : ℝ) * (ρ : ℝ) < ‖x‖ := by linarith
    have hx0 : 0 < ‖x‖ := (by positivity : 0 < (ρ : ℝ) + (γ : ℝ) * (ρ : ℝ)).trans hxρ
    have hc : 0 ≤ 1 - (γ : ℝ) * (ρ : ℝ) / ‖x‖ := by
      rw [sub_nonneg, div_le_one hx0]
      linarith
    have hnorm : ‖(1 - (γ : ℝ) * (ρ : ℝ) / ‖x‖) • x‖ = ‖x‖ - (γ : ℝ) * (ρ : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hc]
      field_simp
    have hg : ‖((ρ : ℝ) / ‖x‖) • x‖ = (ρ : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    refine eq_prox_generalized_huber_of_exact_minorant ρ γ (g := ((ρ : ℝ) / ‖x‖) • x) ?_ hg.le ?_
    · rw [sub_smul, one_smul, sub_sub_cancel, smul_smul, mul_div_assoc]
    · rw [hnorm, huberFunction_eq_of_lt ρ (lt_of_lt_of_le (by linarith) (le_abs_self _)),
        abs_of_nonneg (by linarith), hg, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp
  · -- Inner branch: the function is `‖·‖² / 2` around the proximal point.
    have hx' : ‖x‖ ≤ ((γ : ℝ) + 1) * (ρ : ℝ) := not_lt.1 hx
    have hnorm : ‖((γ : ℝ) + 1)⁻¹ • x‖ ≤ (ρ : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact hx'
    refine eq_prox_generalized_huber_of_exact_minorant ρ γ (g := ((γ : ℝ) + 1)⁻¹ • x) ?_ hnorm ?_
    · nth_rewrite 1 [← one_smul ℝ x]
      rw [← sub_smul, smul_smul]
      congr 1
      field_simp
      ring
    · rw [huberFunction_eq_of_le ρ (by rwa [abs_norm]), abs_norm, real_inner_self_eq_norm_sq]
      ring

end Proximity

end

end ERealFunction
