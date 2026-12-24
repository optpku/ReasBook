/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

open ContinuousLinearMap
open scoped InnerProductSpace

universe u v

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- The restriction of `T` to `(ker T)ᗮ` has the same range as `T`. -/
private theorem range_comp_subtypeL_orthogonal_ker (T : H →L[ℝ] K) :
    Set.range (T ∘L (T.kerᗮ).subtypeL) = (T.range : Set K) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    -- Subtract from `x` its projection onto `ker T`; this does not change `T x`.
    refine ⟨⟨x - T.ker.starProjection x, T.ker.sub_starProjection_mem_orthogonal x⟩, ?_⟩
    have hproj : T (T.ker.starProjection x) = 0 := T.ker.starProjection_apply_mem x
    change T (x - T.ker.starProjection x) = T x
    rw [map_sub, hproj, sub_zero]

/-- The range of `T` is closed exactly when `T` is bounded below on `(ker T)ᗮ`. -/
private theorem isClosed_range_iff_bounded_below (T : H →L[ℝ] K) :
    IsClosed (T.range : Set K) ↔ ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖ := by
  -- On `(ker T)ᗮ` the operator is injective, so the Banach space criterion applies there.
  let S : T.kerᗮ →L[ℝ] K := T ∘L (T.kerᗮ).subtypeL
  have hS : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).2 fun x hx ↦ ?_
    have hker : (x : H) ∈ T.ker := hx
    exact Subtype.ext (inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hker x.2))
  rw [← range_comp_subtypeL_orthogonal_ker, S.isClosed_range_iff_antilipschitz_of_injective hS]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨((C : ℝ) + 1)⁻¹, by positivity, fun x hx ↦ ?_⟩
    have hbound : ‖x‖ ≤ C * ‖T x‖ := S.bound_of_antilipschitz hC ⟨x, hx⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [norm_nonneg (T x)]
  · rintro ⟨α, hα, h⟩
    refine ⟨(Real.toNNReal α)⁻¹, S.antilipschitz_of_bound fun x ↦ ?_⟩
    rw [NNReal.coe_inv, Real.coe_toNNReal α hα.le, le_inv_mul_iff₀ hα]
    exact h x x.2

/-- If `T` is bounded below on `(ker T)ᗮ`, then `T†` is bounded below on `(ker T†)ᗮ` with the same
constant. -/
private theorem bounded_below_adjoint (T : H →L[ℝ] K)
    (h : ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖) :
    ∃ α > 0, ∀ y ∈ (adjoint T).kerᗮ, α * ‖y‖ ≤ ‖adjoint T y‖ := by
  have hclosed : IsClosed (T.range : Set K) := (isClosed_range_iff_bounded_below T).2 h
  obtain ⟨α, hα, hT⟩ := h
  refine ⟨α, hα, fun y hy ↦ ?_⟩
  -- Since `range T` is closed, `y = T x` for some `x ∈ (ker T)ᗮ`.
  rw [orthogonal_ker, adjoint_adjoint, hclosed.submodule_topologicalClosure_eq,
    ← SetLike.mem_coe, ← range_comp_subtypeL_orthogonal_ker] at hy
  obtain ⟨⟨x, hx⟩, rfl⟩ := hy
  change α * ‖T x‖ ≤ ‖adjoint T (T x)‖
  -- Then `‖T x‖ ^ 2 = ⟪x, T† (T x)⟫ ≤ ‖x‖ * ‖T† (T x)‖`, and `α * ‖x‖ ≤ ‖T x‖`.
  have hsq : ‖T x‖ * ‖T x‖ ≤ ‖x‖ * ‖adjoint T (T x)‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, ← adjoint_inner_right]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (T x)).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [hT x hx, norm_nonneg (adjoint T (T x))]

/-- Being bounded below off the kernel is the same condition for `T ∘L T†` and for `T†`. -/
private theorem bounded_below_comp_adjoint_iff (T : H →L[ℝ] K) :
    (∃ α > 0, ∀ y ∈ (T ∘L adjoint T).kerᗮ, α * ‖y‖ ≤ ‖(T ∘L adjoint T) y‖) ↔
      ∃ α > 0, ∀ y ∈ (adjoint T).kerᗮ, α * ‖y‖ ≤ ‖adjoint T y‖ := by
  have hker : (T ∘L adjoint T).ker = (adjoint T).ker := by
    simpa only [adjoint_adjoint] using ker_adjoint_comp_self (adjoint T)
  rw [hker]
  constructor
  · rintro ⟨α, hα, h⟩
    refine ⟨(‖T‖ + 1)⁻¹ * α, by positivity, fun y hy ↦ ?_⟩
    rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
    calc α * ‖y‖ ≤ ‖T (adjoint T y)‖ := h y hy
      _ ≤ ‖T‖ * ‖adjoint T y‖ := T.le_opNorm _
      _ ≤ (‖T‖ + 1) * ‖adjoint T y‖ := by gcongr; linarith
  · rintro ⟨α, hα, h⟩
    refine ⟨α * α, by positivity, fun y hy ↦ ?_⟩
    change α * α * ‖y‖ ≤ ‖T (adjoint T y)‖
    -- `‖T† y‖ ^ 2 = ⟪T (T† y), y⟫ ≤ ‖T (T† y)‖ * ‖y‖`
    have hsq : ‖adjoint T y‖ * ‖adjoint T y‖ ≤ ‖T (adjoint T y)‖ * ‖y‖ := by
      rw [← real_inner_self_eq_norm_mul_norm, adjoint_inner_right]
      exact real_inner_le_norm _ _
    rcases (norm_nonneg y).eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ hpos
      nlinarith [h y hy, mul_nonneg hα.le hpos.le]

/-- Fact 2.26: for a bounded operator between real Hilbert spaces, closedness of the ranges of
`T`, `T†`, and `T ∘L T†` is equivalent to a uniform lower bound for `‖T x‖` on `(ker T)ᗮ`. -/
-- Proof sketch: combine the orthogonal-kernel and orthogonal-range identities for adjoints with
-- the Banach closed-range criterion applied to the restriction of `T` to `(ker T)ᗮ`, and use the
-- standard `TFAE` package to organize the four equivalent clauses.
theorem continuousLinearMap_tfae_closed_range (T : H →L[ℝ] K) :
    List.TFAE
      [IsClosed (T.range : Set K),
        IsClosed ((adjoint T).range : Set H),
        IsClosed (((T ∘L adjoint T).range : Set K)),
        ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖] := by
  have hadjoint : (∃ α > 0, ∀ y ∈ (adjoint T).kerᗮ, α * ‖y‖ ≤ ‖adjoint T y‖) ↔
      ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖ :=
    ⟨fun h ↦ by simpa only [adjoint_adjoint] using bounded_below_adjoint (adjoint T) h,
      bounded_below_adjoint T⟩
  tfae_have 1 ↔ 4 := isClosed_range_iff_bounded_below T
  tfae_have 2 ↔ 4 := (isClosed_range_iff_bounded_below (adjoint T)).trans hadjoint
  tfae_have 3 ↔ 4 := (isClosed_range_iff_bounded_below (T ∘L adjoint T)).trans
    ((bounded_below_comp_adjoint_iff T).trans hadjoint)
  tfae_finish

namespace ContinuousLinearMap

/-- Closedness of `range (T ∘L T†)` is equivalent to closedness of `range T`. -/
theorem isClosed_range_comp_adjoint_iff (T : H →L[ℝ] K) :
    IsClosed (((T ∘L adjoint T).range : Set K)) ↔ IsClosed (T.range : Set K) := by
  have h₁ :
      [IsClosed (T.range : Set K),
        IsClosed ((adjoint T).range : Set H),
        IsClosed (((T ∘L adjoint T).range : Set K)),
        ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖][2]? =
        some (IsClosed (((T ∘L adjoint T).range : Set K))) := by
    rfl
  have h₂ :
      [IsClosed (T.range : Set K),
        IsClosed ((adjoint T).range : Set H),
        IsClosed (((T ∘L adjoint T).range : Set K)),
        ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖][0]? =
        some (IsClosed (T.range : Set K)) := by
    rfl
  exact List.TFAE.out (continuousLinearMap_tfae_closed_range T) 2 0 h₁ h₂

/-- Closedness of `range T` is equivalent to closedness of `range T†`. -/
theorem isClosed_range_iff_isClosed_range_adjoint (T : H →L[ℝ] K) :
    IsClosed (T.range : Set K) ↔ IsClosed ((adjoint T).range : Set H) := by
  simpa using (List.TFAE.out (continuousLinearMap_tfae_closed_range T) 0 1)

/-- Closedness of `range T` is equivalent to a uniform lower bound for `‖T x‖` on `(ker T)ᗮ`. -/
theorem isClosed_range_iff_exists_pos_le_norm_of_mem_orthogonal_ker (T : H →L[ℝ] K) :
    IsClosed (T.range : Set K) ↔ ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖ := by
  simpa using (List.TFAE.out (continuousLinearMap_tfae_closed_range T) 0 3)

end ContinuousLinearMap
