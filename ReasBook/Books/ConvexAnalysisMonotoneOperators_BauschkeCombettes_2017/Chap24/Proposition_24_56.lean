/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_42
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Corollary_9_10
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_16
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_9
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Example_16_13
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_1

open InnerProductSpace
open scoped InnerProductSpace Pointwise

universe u

namespace ERealFunction

noncomputable section

section PerspectiveProximalFormula

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.normedSpace Prod.pseudoMetricSpaceMax
attribute [local instance] scalar_prod_pseudoMetricSpace_l2
attribute [local instance] scalar_prod_normedAddCommGroup_l2
attribute [local instance] scalar_prod_normedSpace_l2
attribute [local instance] scalar_prod_completeSpace_l2
attribute [local instance] scalar_prod_innerProductSpace_l2

variable (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H))

/-- Proposition 24.56 (1): if `φ ∈ Γ₀(H)` and `dom φ* = H`, then the closed perspective
`(24.103)` belongs to `Γ₀(ℝ × H)`. -/
theorem closedPerspective_mem_gammaZero_of_conjugate_domain_univ
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ) :
    closedPerspective φ hφ.2.nonempty ∈ Γ₀(ℝ × H) :=
  closedPerspective_mem_gammaZero φ hφ

/-- Helper for Proposition 24.56: the `EReal`-valued closed perspective is the lower
semicontinuous convex envelope of the ordinary perspective. -/
private lemma closedPerspectiveAsEReal_eq_lowerSemicontinuousConvexEnvelopePerspective :
    (fun z : ℝ × H ↦ (closedPerspective φ hφ.2.nonempty z : EReal)) =
      lowerSemicontinuousConvexEnvelope (perspective φ.asEReal) := by
  -- Proposition 9.42 first identifies the closed perspective with the lower semicontinuous
  -- envelope of the perspective.
  have hclosed :
      (fun z : ℝ × H ↦ (closedPerspective φ hφ.2.nonempty z : EReal)) =
        lowerSemicontinuousEnvelope (perspective φ.asEReal) := by
    funext z
    rw [closedPerspective_coe]
    simpa using
      congrFun
        (lowerSemicontinuousEnvelope_perspective_eq_closedPerspectiveEReal
          φ hφ) z |>.symm
  -- The perspective epigraph is convex, so the lower semicontinuous and convex envelopes agree.
  have hperspective_convex :
      Convex ℝ (epigraph (perspective φ.asEReal)) := by
    exact
      convex_epigraph_perspective φ.asEReal
        (convex_epigraph_coe_of_convexOn_local hφ.2)
  rw [hclosed]
  symm
  exact
    lowerSemicontinuousConvexEnvelope_eq_lowerSemicontinuousEnvelope_of_convex_epigraph
      (perspective φ.asEReal) hperspective_convex

/-- Helper for Proposition 24.56: the conjugate of the closed perspective is the indicator of the
perspective-conjugate set from Example 13.9. -/
private lemma closedPerspectiveConjugate_eq_indicator_perspectiveConjugateSet
    (z : ℝ × H) :
    ((closedPerspective φ hφ.2.nonempty)∗[closedPerspective_mem_gammaZero φ hφ] z : EReal) =
      (ι[perspectiveConjugateSet φ] z : EReal) := by
  -- Rewrite the packaged conjugate to the raw `EReal` conjugate.
  rw [gammaZeroConjugate_apply]
  -- Then normalize the closed perspective through the lower semicontinuous convex envelope.
  calc
    (Function.asEReal (closedPerspective φ hφ.2.nonempty))∗ z =
        (lowerSemicontinuousConvexEnvelope (perspective φ.asEReal))∗ z := by
          simpa [Function.asEReal] using
            congrArg (fun F : ℝ × H → EReal ↦ F∗ z)
              (closedPerspectiveAsEReal_eq_lowerSemicontinuousConvexEnvelopePerspective
                φ hφ)
    _ = (perspective φ.asEReal)∗ z := by
          rw [conjugate_lowerSemicontinuousConvexEnvelope_eq]
    _ = (ι[perspectiveConjugateSet φ] z : EReal) := by
          simpa using
            congrFun (conjugate_perspective_eq_indicator_perspectiveConjugateSet
              φ hφ.2.nonempty) z

/-- Helper for Proposition 24.56: the indicator of the perspective-conjugate set belongs to
`Γ₀(ℝ × H)` because it is the conjugate of the closed perspective. -/
private lemma perspectiveConjugateSet_indicator_mem_gammaZero
    (hφ_local : φ ∈ Γ₀(H)) :
    (ι[perspectiveConjugateSet φ]) ∈ Γ₀(ℝ × H) := by
  have hconj :
      (closedPerspective φ hφ_local.2.nonempty)∗[closedPerspective_mem_gammaZero φ hφ_local] =
        ι[perspectiveConjugateSet φ] := by
    funext z
    apply Subtype.ext
    exact
      closedPerspectiveConjugate_eq_indicator_perspectiveConjugateSet
        φ hφ_local z
  -- Transport `Γ₀` membership across the identified conjugate.
  simpa [hconj] using
    gammaZeroConjugate_mem_gammaZero (closedPerspective_mem_gammaZero φ hφ_local)

/-- Helper for Proposition 24.56: conversely, the conjugate of the indicator of the
perspective-conjugate set is the closed perspective. -/
private lemma indicatorConjugate_eq_closedPerspective :
    (ι[perspectiveConjugateSet φ])∗[perspectiveConjugateSet_indicator_mem_gammaZero
      φ hφ] =
      closedPerspective φ hφ.2.nonempty := by
  funext z
  apply Subtype.ext
  have hconj_asEReal :
      Function.asEReal (ι[perspectiveConjugateSet φ]) =
        (Function.asEReal (closedPerspective φ hφ.2.nonempty))∗ := by
    funext y
    exact
      closedPerspectiveConjugate_eq_indicator_perspectiveConjugateSet
        φ hφ y |>.symm
  calc
    (((ι[perspectiveConjugateSet φ])∗[
        perspectiveConjugateSet_indicator_mem_gammaZero φ hφ] z : Set.Ioi (⊥ : EReal)) :
          EReal) =
        (Function.asEReal (ι[perspectiveConjugateSet φ]))∗ z := by
          rw [gammaZeroConjugate_apply]
    _ = ((Function.asEReal (closedPerspective φ hφ.2.nonempty))∗)∗ z := by
          rw [hconj_asEReal]
    _ = (closedPerspective φ hφ.2.nonempty z : EReal) := by
          simpa [Function.asEReal, gammaZeroConjugate_apply] using
            congrFun (biconjugate_eq_of_mem_gammaZero (closedPerspective_mem_gammaZero φ hφ)) z

/-- Helper for Proposition 24.56: Moreau's decomposition rewrites the scaled prox of the closed
perspective through the scaled prox of the indicator of `perspectiveConjugateSet φ`. -/
private lemma scaledProx_closedPerspective_eq_sub_scaled_indicatorProx
    (γ : PosReal) (ξ : ℝ) (x : H) :
    Prox[γ, closedPerspective φ hφ.2.nonempty, closedPerspective_mem_gammaZero φ hφ] (ξ, x) =
      (ξ, x) -
        (γ : ℝ) •
          Prox[(γ⁻¹ : PosReal), ι[perspectiveConjugateSet φ],
            perspectiveConjugateSet_indicator_mem_gammaZero φ hφ]
            (((γ : ℝ)⁻¹) • (ξ, x)) := by
  -- Apply Proposition 24.8 to the indicator set and then rewrite its conjugate
  -- back to the closed perspective via the conjugate pair above.
  simpa [indicatorConjugate_eq_closedPerspective φ hφ] using
    prox_conjugate_eq_sub_scaled_primal_prox
      (perspectiveConjugateSet_indicator_mem_gammaZero φ hφ)
      γ (ξ, x)

omit [CompleteSpace H] in
/-- Helper for Proposition 24.56: if `dom φ* = H`, then `φ*` is given by its real values. -/
private lemma conjugate_eq_coe_toReal (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ) (y : H) :
    (φ∗[hφ] y : EReal) = (((φ∗[hφ] y : EReal).toReal : ℝ) : EReal) :=
  (EReal.coe_toReal (mem_effectiveDomain_iff.1 (hdom_conj ▸ Set.mem_univ y)).ne
    (φ∗[hφ] y).2.ne').symm

omit [CompleteSpace H] in
/-- Helper for Proposition 24.56: if `dom φ* = H`, then the coefficient `ξ + γ φ*(y)` is real. -/
private lemma coefficient_eq_coe (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ)
    (γ : PosReal) (ξ : ℝ) (y : H) :
    (ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] y : EReal) =
      ((ξ + (γ : ℝ) * (φ∗[hφ] y : EReal).toReal : ℝ) : EReal) := by
  rw [conjugate_eq_coe_toReal φ hφ hdom_conj y, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.toReal_coe]

omit [CompleteSpace H] in
/-- Helper for Proposition 24.56: if `dom φ* = H`, then membership in the perspective-conjugate
set is a real inequality. -/
private lemma mem_perspectiveConjugateSet_iff_toReal
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ) (μ : ℝ) (y : H) :
    (μ, y) ∈ perspectiveConjugateSet φ ↔ μ + (φ∗[hφ] y : EReal).toReal ≤ 0 := by
  change (μ : EReal) + (φ∗[hφ] y : EReal) ≤ 0 ↔ _
  rw [conjugate_eq_coe_toReal φ hφ hdom_conj y, ← EReal.coe_add, EReal.toReal_coe,
    ← EReal.coe_zero, EReal.coe_le_coe_iff]

/-- Helper for Proposition 24.56: the scaled prox of the indicator of the perspective-conjugate set
at `γ⁻¹ z` is the point `q` of that set characterized by the variational inequality for
`z - γ q`. -/
private lemma eq_indicatorProx_iff (γ : PosReal) (z q : ℝ × H) :
    q = Prox[(γ⁻¹ : PosReal), ι[perspectiveConjugateSet φ],
        perspectiveConjugateSet_indicator_mem_gammaZero φ hφ] (((γ : ℝ)⁻¹) • z) ↔
      q ∈ perspectiveConjugateSet φ ∧
        ∀ w ∈ perspectiveConjugateSet φ, ⟪w - q, z - (γ : ℝ) • q⟫_ℝ ≤ 0 := by
  have hγ : (γ : ℝ) ≠ 0 := γ.2.ne'
  have hcoe : ((γ⁻¹ : PosReal) : ℝ)⁻¹ = (γ : ℝ) := inv_inv _
  have hin : ∀ w ∈ perspectiveConjugateSet φ, (ι[perspectiveConjugateSet φ] w : EReal) = 0 :=
    fun w hw ↦ by simp [indicator_apply, hw]
  have hout : ∀ w ∉ perspectiveConjugateSet φ, (ι[perspectiveConjugateSet φ] w : EReal) = ⊤ :=
    fun w hw ↦ by simp [indicator_apply, hw]
  rw [eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential, hcoe, smul_sub,
    smul_inv_smul₀ hγ, mem_subdifferential_iff]
  constructor
  · intro h
    have hle : ∀ w, ((⟪w - q, z - (γ : ℝ) • q⟫_ℝ : ℝ) : EReal) +
        (ι[perspectiveConjugateSet φ] q : EReal) ≤ (ι[perspectiveConjugateSet φ] w : EReal) := h
    have hq : q ∈ perspectiveConjugateSet φ := by
      by_contra hq
      obtain ⟨w, hw⟩ := (perspectiveConjugateSet_indicator_mem_gammaZero φ hφ).2.nonempty
      have hw' := hle w
      rw [hout q hq, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hw'
      exact (mem_effectiveDomain_iff.1 hw).ne (top_le_iff.1 hw')
    refine ⟨hq, fun w hw ↦ ?_⟩
    have hw' := hle w
    rw [hin q hq, hin w hw, add_zero] at hw'
    exact_mod_cast hw'
  · rintro ⟨hq, h⟩ w
    change ((⟪w - q, z - (γ : ℝ) • q⟫_ℝ : ℝ) : EReal) +
      (ι[perspectiveConjugateSet φ] q : EReal) ≤ (ι[perspectiveConjugateSet φ] w : EReal)
    by_cases hw : w ∈ perspectiveConjugateSet φ
    · rw [hin q hq, hin w hw, add_zero]
      exact_mod_cast h w hw
    · rw [hout w hw]
      exact le_top

/-- Helper for Proposition 24.56: a solution `p` with subgradient `u` and positive coefficient
determines the proximal point of the closed perspective. -/
private lemma scaledProx_closedPerspective_eq_of_solution
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ) (γ : PosReal) (ξ : ℝ) (x : H) {p u : H}
    (hu : u ∈ (∂ (φ∗[hφ])) p) (hpos : 0 < ξ + (γ : ℝ) * (φ∗[hφ] p : EReal).toReal)
    (hx : x - (γ : ℝ) • p = (ξ + (γ : ℝ) * (φ∗[hφ] p : EReal).toReal) • u) :
    Prox[γ, closedPerspective φ hφ.2.nonempty, closedPerspective_mem_gammaZero φ hφ] (ξ, x) =
      (ξ + (γ : ℝ) * (φ∗[hφ] p : EReal).toReal, x - (γ : ℝ) • p) := by
  have hresidual : (ξ, x) - (γ : ℝ) • ((-(φ∗[hφ] p : EReal).toReal, p) : ℝ × H) =
      (ξ + (γ : ℝ) * (φ∗[hφ] p : EReal).toReal, x - (γ : ℝ) • p) := by
    ext
    · simp
    · simp
  -- The indicator prox is the boundary point `(-φ*(p), p)`.
  have hq := (eq_indicatorProx_iff φ hφ γ (ξ, x) (-(φ∗[hφ] p : EReal).toReal, p)).2 ⟨by
    rw [mem_perspectiveConjugateSet_iff_toReal φ hφ hdom_conj, neg_add_cancel], by
    rintro ⟨μ, v⟩ hw
    rw [mem_perspectiveConjugateSet_iff_toReal φ hφ hdom_conj] at hw
    rw [hresidual, hx]
    change (μ - -(φ∗[hφ] p : EReal).toReal) * (ξ + (γ : ℝ) * (φ∗[hφ] p : EReal).toReal) +
      ⟪v - p, (ξ + (γ : ℝ) * (φ∗[hφ] p : EReal).toReal) • u⟫_ℝ ≤ 0
    have hsub : ((⟪v - p, u⟫_ℝ : ℝ) : EReal) + (φ∗[hφ] p : EReal) ≤ (φ∗[hφ] v : EReal) :=
      (mem_subdifferential_iff _ p u).1 hu v
    rw [conjugate_eq_coe_toReal φ hφ hdom_conj p, conjugate_eq_coe_toReal φ hφ hdom_conj v,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    rw [real_inner_smul_right]
    have hsum : μ + (φ∗[hφ] p : EReal).toReal + ⟪v - p, u⟫_ℝ ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le hsum
    linarith⟩
  rw [scaledProx_closedPerspective_eq_sub_scaled_indicatorProx φ hφ, ← hq, hresidual]

/-- Proposition 24.56 (2): if `φ ∈ Γ₀(H)`, if `dom φ* = H`, if `γ ∈ ℝ_{++}`, and if
`ξ + γ φ*(γ⁻¹ • x) ≤ 0`, then the proximal point of the closed perspective `(24.103)` at
`(ξ, x)` is `(0, 0)`. -/
theorem scaledProx_closedPerspective_eq_zero_of_conjugate_test_nonpos
    (γ : PosReal) (ξ : ℝ) (x : H)
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ)
    (htest :
      (ξ : EReal) +
          ((γ : ℝ) : EReal) * (φ∗[hφ] ((γ : ℝ)⁻¹ • x) : EReal) ≤
        0) :
    Prox[γ, closedPerspective φ hφ.2.nonempty, closedPerspective_mem_gammaZero φ hφ] (ξ, x) =
      (0, 0) := by
  have hγ : 0 < (γ : ℝ) := γ.2
  rw [coefficient_eq_coe φ hφ hdom_conj, ← EReal.coe_zero, EReal.coe_le_coe_iff] at htest
  -- The test says that `γ⁻¹ (ξ, x)` already lies in the perspective-conjugate set.
  have hq := (eq_indicatorProx_iff φ hφ γ (ξ, x) ((γ : ℝ)⁻¹ • ((ξ, x) : ℝ × H))).2 ⟨by
    change ((γ : ℝ)⁻¹ * ξ, (γ : ℝ)⁻¹ • x) ∈ perspectiveConjugateSet φ
    rw [mem_perspectiveConjugateSet_iff_toReal φ hφ hdom_conj]
    have := mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hγ).le htest
    rwa [mul_add, inv_mul_cancel_left₀ hγ.ne'] at this, fun w _ ↦ by
    rw [smul_inv_smul₀ hγ.ne', sub_self, inner_zero_right]⟩
  rw [scaledProx_closedPerspective_eq_sub_scaled_indicatorProx φ hφ, ← hq,
    smul_inv_smul₀ hγ.ne', sub_self]
  rfl

/-- Proposition 24.56 (3): if `φ ∈ Γ₀(H)`, if `dom φ* = H`, if `γ ∈ ℝ_{++}`, and if
`0 < ξ + γ φ*(γ⁻¹ • x)`, then there is a unique `p` with positive coefficient `ξ + γ φ*(p)`
solving `x - γ • p ∈ (ξ + γ φ*(p)) ∂ φ*(p)`. Positivity is needed for uniqueness: for
`φ = ‖·‖² / 2` on `ℝ`, `γ = 1`, `ξ = -23/2` and `x = 10`, the inclusion alone has the solutions
`5`, `-1` and `-4`. -/
theorem existsUnique_solution_of_conjugate_test_pos
    (γ : PosReal) (ξ : ℝ) (x : H)
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ)
    (htest :
      0 <
        (ξ : EReal) +
          ((γ : ℝ) : EReal) * (φ∗[hφ] ((γ : ℝ)⁻¹ • x) : EReal)) :
    ∃! p : H,
      0 < (ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal) ∧
        x - (γ : ℝ) • p ∈
          ((((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal)).toReal) •
            (∂ (φ∗[hφ])) p) := by
  have hγ : 0 < (γ : ℝ) := γ.2
  have hcoef := coefficient_eq_coe φ hφ hdom_conj γ ξ
  have hmem := mem_perspectiveConjugateSet_iff_toReal φ hφ hdom_conj
  simp only [hcoef, EReal.toReal_coe, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at htest ⊢
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- Project `γ⁻¹ (ξ, x)` onto the perspective-conjugate set.
    obtain ⟨hqC, hvar⟩ := (eq_indicatorProx_iff φ hφ γ (ξ, x) _).1 rfl
    generalize Prox[(γ⁻¹ : PosReal), ι[perspectiveConjugateSet φ],
      perspectiveConjugateSet_indicator_mem_gammaZero φ hφ] ((γ : ℝ)⁻¹ • ((ξ, x) : ℝ × H)) = q
        at hqC hvar
    obtain ⟨μ, p⟩ := q
    rw [hmem] at hqC
    have hineq : ∀ (s : ℝ) (v : H), s + (φ∗[hφ] v : EReal).toReal ≤ 0 →
        (s - μ) * (ξ - (γ : ℝ) * μ) + ⟪v - p, x - (γ : ℝ) • p⟫_ℝ ≤ 0 :=
      fun s v hsv ↦ hvar (s, v) ((hmem s v).2 hsv)
    -- The first component of the residual is nonnegative, and it cannot vanish.
    have hnonneg : 0 ≤ ξ - (γ : ℝ) * μ := by
      have h := hineq (μ - 1) p (by linarith)
      rw [sub_self, inner_zero_left] at h
      linarith
    have hne : ξ - (γ : ℝ) * μ ≠ 0 := by
      intro hzero
      have h := hineq (-(φ∗[hφ] (p + (x - (γ : ℝ) • p)) : EReal).toReal)
        (p + (x - (γ : ℝ) • p)) (by linarith)
      rw [hzero, mul_zero, zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
      have hxp : x - (γ : ℝ) • p = 0 := by
        have h0 : ‖x - (γ : ℝ) • p‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
      rw [show (γ : ℝ)⁻¹ • x = p by
        rw [sub_eq_zero.1 hxp, inv_smul_smul₀ hγ.ne']] at htest
      have := mul_le_mul_of_nonneg_left hqC hγ.le
      linarith
    have hpos : 0 < ξ - (γ : ℝ) * μ := lt_of_le_of_ne hnonneg (Ne.symm hne)
    -- Hence the projection lies on the graph of `-φ*`.
    have hμ : μ = -(φ∗[hφ] p : EReal).toReal := by
      have h := hineq (-(φ∗[hφ] p : EReal).toReal) p (by linarith)
      rw [sub_self, inner_zero_left, add_zero] at h
      nlinarith
    rw [hμ, mul_neg, sub_neg_eq_add] at hpos
    refine ⟨p, hpos, ⟨(ξ + (γ : ℝ) * (φ∗[hφ] p : EReal).toReal)⁻¹ • (x - (γ : ℝ) • p), ?_,
      smul_inv_smul₀ hpos.ne' _⟩⟩
    rw [mem_subdifferential_iff]
    intro v
    change ((⟪v - p, (ξ + (γ : ℝ) * (φ∗[hφ] p : EReal).toReal)⁻¹ • (x - (γ : ℝ) • p)⟫_ℝ : ℝ) :
      EReal) + (φ∗[hφ] p : EReal) ≤ (φ∗[hφ] v : EReal)
    have h := hineq (-(φ∗[hφ] v : EReal).toReal) v (by linarith)
    rw [conjugate_eq_coe_toReal φ hφ hdom_conj p, conjugate_eq_coe_toReal φ hφ hdom_conj v,
      ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.toReal_coe, real_inner_smul_right,
      ← le_sub_iff_add_le, inv_mul_le_iff₀ hpos]
    rw [hμ, mul_neg, sub_neg_eq_add] at h
    linarith
  · -- Two solutions give the same proximal point, whose second component determines `p`.
    rintro p p' ⟨hpos, u, hu, hx⟩ ⟨hpos', u', hu', hx'⟩
    have h := (scaledProx_closedPerspective_eq_of_solution φ hφ hdom_conj γ ξ x hu hpos
      hx.symm).symm.trans (scaledProx_closedPerspective_eq_of_solution φ hφ hdom_conj γ ξ x hu'
        hpos' hx'.symm)
    have h2 := (Prod.mk.inj h).2
    exact smul_right_injective H hγ.ne' (sub_right_injective h2)

/-- Proposition 24.56 (4): in the positive case of Proposition 24.56 (3), if `p` has positive
coefficient `ξ + γ φ*(p)` and solves the inclusion `x - γ • p ∈ (ξ + γ φ*(p)) ∂ φ*(p)`, then the
proximal point of `(24.103)` is `(ξ + γ φ*(p), x - γ • p)`. -/
theorem scaledProx_closedPerspective_eq_pair_of_conjugate_test_pos
    (γ : PosReal) (ξ : ℝ) (x : H)
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ)
    (htest :
      0 <
        (ξ : EReal) +
          ((γ : ℝ) : EReal) * (φ∗[hφ] ((γ : ℝ)⁻¹ • x) : EReal))
    {p : H}
    (hpos : 0 < (ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal))
    (hp :
      x - (γ : ℝ) • p ∈
        ((((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal)).toReal) •
          (∂ (φ∗[hφ])) p)) :
    Prox[γ, closedPerspective φ hφ.2.nonempty, closedPerspective_mem_gammaZero φ hφ] (ξ, x) =
      ((((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal)).toReal),
        x - (γ : ℝ) • p) := by
  rw [coefficient_eq_coe φ hφ hdom_conj] at hpos hp ⊢
  rw [EReal.toReal_coe] at hp ⊢
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hpos
  obtain ⟨u, hu, hx⟩ := hp
  exact scaledProx_closedPerspective_eq_of_solution φ hφ hdom_conj γ ξ x hu hpos hx.symm

private lemma differentiableSolution_eq_of_closedPerspective_subdifferential_inclusion
    (γ : PosReal) (ξ : ℝ) (x : H)
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ) {p gradp : H}
    (hp :
      x - (γ : ℝ) • p ∈
        ((((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal)).toReal) •
          (∂ (φ∗[hφ])) p))
    (hgrad :
      HasGateauxDerivativeAt
        (fun y ↦ ((φ∗[hφ] y : EReal).toReal))
        (toDualMap ℝ H gradp) p) :
    x =
        (γ : ℝ) • p +
          (((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal)).toReal) • gradp := by
  obtain ⟨u, hu, hx⟩ := hp
  -- The subdifferential of `φ*` at `p` is the singleton `{gradp}`.
  have hsingleton :=
    subdifferential_eq_singleton_of_hasGateauxDerivativeAt_of_mem_interior_effectiveDomain
      (gammaZeroConjugate_mem_gammaZero hφ) (x := p)
      (by rw [hdom_conj, interior_univ]; exact Set.mem_univ p) hgrad
  rw [hsingleton, Set.mem_singleton_iff] at hu
  rw [← hu]
  exact (add_eq_of_eq_sub' hx).symm

/-- Proposition 24.56 (5): if `dom φ* = H`, in the positive case
`0 < ξ + γ φ*(γ⁻¹ • x)`, if `p` solves the inclusion
`x - γ • p ∈ (ξ + γ φ*(p)) ∂ φ*(p)` and if `φ*` is Gâteaux differentiable at `p`
with gradient `gradp`, then `p` satisfies
`x = γ • p + (ξ + γ φ*(p)) • gradp`. -/
theorem differentiableSolution_eq_of_conjugate_test_pos
    (γ : PosReal) (ξ : ℝ) (x : H)
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ) {p gradp : H}
    (htest :
      0 <
        (ξ : EReal) +
          ((γ : ℝ) : EReal) * (φ∗[hφ] ((γ : ℝ)⁻¹ • x) : EReal))
    (hp :
      x - (γ : ℝ) • p ∈
        ((((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal)).toReal) •
          (∂ (φ∗[hφ])) p))
    (hgrad :
      HasGateauxDerivativeAt
        (fun y ↦ ((φ∗[hφ] y : EReal).toReal))
        (toDualMap ℝ H gradp) p) :
    x =
        (γ : ℝ) • p +
          (((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal)).toReal) • gradp :=
  differentiableSolution_eq_of_closedPerspective_subdifferential_inclusion φ hφ γ ξ x hdom_conj
    hp hgrad

/-- Proposition 24.56 (6): if `dom φ* = H`, in the positive case
`0 < ξ + γ φ*(γ⁻¹ • x)`, if `p` has positive coefficient `ξ + γ φ*(p)` and solves the inclusion
`x - γ • p ∈ (ξ + γ φ*(p)) ∂ φ*(p)` and if `φ*` is Gâteaux differentiable at `p`
with gradient `gradp`, then `p` is the unique differentiable solution with positive coefficient of
`x = γ • p + (ξ + γ φ*(p)) • ∇ φ*(p)`. -/
theorem unique_differentiableSolution_of_conjugate_test_pos
    (γ : PosReal) (ξ : ℝ) (x : H)
    (hdom_conj : effectiveDomain (φ∗[hφ]) = Set.univ) {p gradp : H}
    (htest :
      0 <
        (ξ : EReal) +
          ((γ : ℝ) : EReal) * (φ∗[hφ] ((γ : ℝ)⁻¹ • x) : EReal))
    (hpos : 0 < (ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal))
    (hp :
      x - (γ : ℝ) • p ∈
        ((((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] p : EReal)).toReal) •
          (∂ (φ∗[hφ])) p))
    (hgrad :
      HasGateauxDerivativeAt
        (fun y ↦ ((φ∗[hφ] y : EReal).toReal))
        (toDualMap ℝ H gradp) p) :
    ∀ q gradq : H,
      0 < (ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] q : EReal) →
        HasGateauxDerivativeAt
            (fun y ↦ ((φ∗[hφ] y : EReal).toReal))
            (toDualMap ℝ H gradq) q →
          x =
              (γ : ℝ) • q +
                (((ξ : EReal) + ((γ : ℝ) : EReal) * (φ∗[hφ] q : EReal)).toReal) • gradq →
            q = p := by
  intro q gradq hposq hgradq hq
  -- The gradient equation at `q` is again the inclusion, so part (3) applies.
  have hsingleton :=
    subdifferential_eq_singleton_of_hasGateauxDerivativeAt_of_mem_interior_effectiveDomain
      (gammaZeroConjugate_mem_gammaZero hφ) (x := q)
      (by rw [hdom_conj, interior_univ]; exact Set.mem_univ q) hgradq
  refine (existsUnique_solution_of_conjugate_test_pos φ hφ γ ξ x hdom_conj htest).unique
    ⟨hposq, gradq, ?_, (sub_eq_of_eq_add' hq).symm⟩ ⟨hpos, hp⟩
  rw [hsingleton]
  exact Set.mem_singleton _

end PerspectiveProximalFormula

end

end ERealFunction
