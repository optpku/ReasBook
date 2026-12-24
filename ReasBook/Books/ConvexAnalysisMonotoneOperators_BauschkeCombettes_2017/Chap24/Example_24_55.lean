/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Example_12_21
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_34
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_54

open scoped InnerProductSpace Pointwise

namespace ERealFunction

noncomputable section

/-- The interval `C = [-ρ, ρ]` used in the Berhu example. -/
def berhuInterval (ρ : PosReal) : Set ℝ :=
  Set.Icc (-(ρ : ℝ)) (ρ : ℝ)

/-- The scalar distance term `ψ(ξ) = d(ξ, [-ρ,ρ])^2 / (2ρ)` from the Berhu decomposition. -/
def berhuMoreauPartReal (ρ : PosReal) : ℝ → ℝ :=
  fun ξ ↦ Metric.infDist ξ (berhuInterval ρ) ^ 2 / (2 * (ρ : ℝ))

/-- The extended-real Berhu distance term `ψ = d_C^2 / (2ρ)`. -/
def berhuMoreauPart (ρ : PosReal) : ℝ → Set.Ioi (⊥ : EReal) :=
  (berhuMoreauPartReal ρ).toEReal

/-- Helper for Example 24.55: the support function of `[-1,1]` is the absolute value. -/
private theorem supportFunction_Icc_neg_one_one_apply (ξ : ℝ) :
    σ[Set.Icc (-1 : ℝ) 1] ξ = ((|ξ| : ℝ) : EReal) := by
  have hinner : ∀ u v : ℝ, ⟪u, v⟫_ℝ = u * v := fun u v ↦ by simp [mul_comm]
  rw [supportFunction_eq_sSup_image]
  refine le_antisymm (sSup_le ?_) (le_sSup ?_)
  · rintro _ ⟨u, hu, rfl⟩
    change ((⟪u, ξ⟫_ℝ : ℝ) : EReal) ≤ _
    rw [hinner, EReal.coe_le_coe_iff]
    calc
      u * ξ ≤ |u| * |ξ| := (le_abs_self _).trans (abs_mul u ξ).le
      _ ≤ 1 * |ξ| := mul_le_mul_of_nonneg_right (abs_le.2 hu) (abs_nonneg ξ)
      _ = |ξ| := one_mul _
  · -- The supremum is attained at the endpoint with the sign of `ξ`.
    rcases le_total 0 ξ with hξ | hξ
    · refine ⟨1, by norm_num, ?_⟩
      change ((⟪(1 : ℝ), ξ⟫_ℝ : ℝ) : EReal) = _
      rw [hinner, one_mul, abs_of_nonneg hξ]
    · refine ⟨-1, by norm_num, ?_⟩
      change ((⟪(-1 : ℝ), ξ⟫_ℝ : ℝ) : EReal) = _
      rw [hinner, neg_one_mul, abs_of_nonpos hξ]

/-- The `Γ₀(ℝ)` representative of `σ[[-1,1]]` is `ξ ↦ |ξ|`. -/
theorem supportFunction_Icc_neg_one_one_eq_abs_properIoi :
    properIoi (σ[Set.Icc (-1 : ℝ) 1])
        (isProper_supportFunction_of_nonempty
          (Set.Icc (-1 : ℝ) 1)
          (Set.nonempty_Icc.2 (by norm_num))) =
      (fun ξ : ℝ ↦ |ξ|).toEReal :=
  funext fun ξ ↦ Subtype.ext (supportFunction_Icc_neg_one_one_apply ξ)

/-- The canonical support function `σ[[-1,1]]` belongs to `Γ₀(ℝ)`. -/
theorem supportFunction_Icc_neg_one_one_mem_gammaZero :
    properIoi (σ[Set.Icc (-1 : ℝ) 1])
        (isProper_supportFunction_of_nonempty
          (Set.Icc (-1 : ℝ) 1)
          (Set.nonempty_Icc.2 (by norm_num))) ∈
      Γ₀(ℝ) := by
  simpa using
    example_11_2_2_supportFunction_mem_gammaZero
      (Set.Icc (-1 : ℝ) 1)
      (Set.nonempty_Icc.2 (by norm_num))

/-- The real-valued reverse Huber, or Berhu, function from Example 24.55. -/
def berhuFunctionReal (ρ : PosReal) : ℝ → ℝ :=
  fun ξ ↦
    if (ρ : ℝ) < |ξ| then
      (ξ ^ (2 : ℕ) + (ρ : ℝ) ^ (2 : ℕ)) / (2 * (ρ : ℝ))
    else
      |ξ|

/-- The extended-real Berhu function from Example 24.55. -/
def berhuFunction (ρ : PosReal) : ℝ → Set.Ioi (⊥ : EReal) :=
  (berhuFunctionReal ρ).toEReal

/-- Example 24.55 (1): the Berhu function is `(ξ^2 + ρ^2) / (2ρ)` on `ρ < |ξ|`,
and `|ξ|` on `|ξ| ≤ ρ`, as in `(24.100)`. -/
theorem berhuFunctionReal_eq_piecewise (ρ : PosReal) :
    berhuFunctionReal ρ =
      fun ξ : ℝ ↦
        if (ρ : ℝ) < |ξ| then
          (ξ ^ (2 : ℕ) + (ρ : ℝ) ^ (2 : ℕ)) / (2 * (ρ : ℝ))
        else
          |ξ| :=
  rfl

/-- The interval `[-ρ, ρ]` is nonempty. -/
theorem berhuInterval_nonempty (ρ : PosReal) : Set.Nonempty (berhuInterval ρ) := by
  refine Set.nonempty_Icc.2 ?_
  nlinarith [show (0 : ℝ) < (ρ : ℝ) from ρ.2]

/-- The scalar projector `P_[-ρ,ρ]` appearing in formula `(24.101)`. -/
def berhuIntervalProjection (ρ : PosReal) : ℝ → ℝ :=
  projIccReal (show -(ρ : ℝ) ≤ (ρ : ℝ) by
    nlinarith [show (0 : ℝ) < (ρ : ℝ) from ρ.2])

/-- Helper for Example 24.55: the distance to `[-ρ,ρ]` is `max (|ξ| - ρ) 0`. -/
private theorem infDist_berhuInterval (ρ : PosReal) (ξ : ℝ) :
    Metric.infDist ξ (berhuInterval ρ) = max (|ξ| - (ρ : ℝ)) 0 := by
  have hρ : 0 < (ρ : ℝ) := ρ.2
  refine le_antisymm ?_ ?_
  · by_cases hξ : |ξ| ≤ (ρ : ℝ)
    · rw [Metric.infDist_zero_of_mem (show ξ ∈ berhuInterval ρ from abs_le.1 hξ)]
      exact le_max_right _ _
    · -- Outside the interval, compare with the endpoint on the side of `ξ`.
      have hξ' : (ρ : ℝ) < |ξ| := not_le.1 hξ
      refine le_trans ?_ (le_max_left _ _)
      rcases le_total 0 ξ with h0 | h0
      · rw [abs_of_nonneg h0] at hξ' ⊢
        refine (Metric.infDist_le_dist_of_mem
          (show (ρ : ℝ) ∈ berhuInterval ρ from ⟨by linarith, le_rfl⟩)).trans_eq ?_
        rw [Real.dist_eq, abs_of_pos (by linarith)]
      · rw [abs_of_nonpos h0] at hξ' ⊢
        refine (Metric.infDist_le_dist_of_mem
          (show -(ρ : ℝ) ∈ berhuInterval ρ from ⟨le_rfl, by linarith⟩)).trans_eq ?_
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        ring
  · rw [Metric.le_infDist (berhuInterval_nonempty ρ)]
    intro y hy
    refine max_le ?_ dist_nonneg
    have hyρ : |y| ≤ (ρ : ℝ) := abs_le.2 hy
    rw [Real.dist_eq]
    linarith [abs_sub_abs_le_abs_sub ξ y]

/-- The distance term `ψ` is the `ρ`-Moreau envelope of the indicator of `[-ρ,ρ]`. -/
theorem berhuMoreauPart_eq_indicatorMoreauEnvelope (ρ : PosReal) :
    berhuMoreauPart ρ = {}^[ρ] ι[berhuInterval ρ] := by
  funext ξ
  have hdist : (Metric.infEDist ξ (berhuInterval ρ) : EReal) =
      ((Metric.infDist ξ (berhuInterval ρ) : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top (berhuInterval_nonempty ρ)),
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rfl
  refine Eq.trans ?_
    (congrFun (indicator_moreauEnvelope_eq_scaled_sq_infEDist (berhuInterval ρ) ρ) ξ).symm
  change ((Metric.infDist ξ (berhuInterval ρ) ^ 2 / (2 * (ρ : ℝ)) : ℝ) : EReal) =
    (Metric.infEDist ξ (berhuInterval ρ) : EReal) ^ 2 / (2 * ((ρ : ℝ) : EReal))
  rw [hdist, EReal.coe_div, EReal.coe_pow, EReal.coe_mul]
  rfl

/-- Helper for Example 24.55: the indicator of `[-ρ,ρ]` belongs to `Γ₀(ℝ)`. -/
private theorem indicator_berhuInterval_mem_gammaZero (ρ : PosReal) :
    ι[berhuInterval ρ] ∈ Γ₀(ℝ) :=
  indicator_mem_gammaZero_of_nonempty_isClosed_convex (berhuInterval_nonempty ρ) isClosed_Icc
    (convex_Icc _ _)

/-- Helper for Example 24.55: the packaged Moreau envelope of the indicator is `ψ`. -/
private theorem properIoi_indicatorMoreauEnvelope_eq_berhuMoreauPart (ρ : PosReal) :
    properIoi ({}^[ρ] ι[berhuInterval ρ])
        (moreauEnvelope_isProper_of_mem_gammaZero (indicator_berhuInterval_mem_gammaZero ρ) ρ) =
      berhuMoreauPart ρ :=
  funext fun ξ ↦ Subtype.ext (congrFun (berhuMoreauPart_eq_indicatorMoreauEnvelope ρ) ξ).symm

/-- The Berhu distance term belongs to `Γ₀(ℝ)`. -/
theorem berhuMoreauPart_mem_gammaZero (ρ : PosReal) :
    berhuMoreauPart ρ ∈ Γ₀(ℝ) := by
  rw [← properIoi_indicatorMoreauEnvelope_eq_berhuMoreauPart ρ]
  exact moreauEnvelope_mem_gammaZero (indicator_berhuInterval_mem_gammaZero ρ) ρ

/-- The finite representative of `berhuMoreauPart ρ` is finite on a neighborhood of `0`. -/
theorem zero_mem_interior_effectiveDomain_berhuMoreauPart (ρ : PosReal) :
    0 ∈ interior (effectiveDomain (berhuMoreauPart ρ)) := by
  rw [berhuMoreauPart, Function.effectiveDomain_toEReal, interior_univ]
  exact Set.mem_univ _

/-- The finite representative of `berhuMoreauPart ρ` has derivative `0` at the origin. -/
theorem hasDerivAt_berhuMoreauPart_zero (ρ : PosReal) :
    HasDerivAt (fun y ↦ (berhuMoreauPart ρ y : EReal).toReal) 0 0 := by
  have hρ : 0 < (ρ : ℝ) := ρ.2
  -- The distance term vanishes on `]-ρ,ρ[`.
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ] with y hy
  change berhuMoreauPartReal ρ y = 0
  rw [berhuMoreauPartReal,
    Metric.infDist_zero_of_mem (show y ∈ berhuInterval ρ from Set.Ioo_subset_Icc_self hy)]
  simp

/-- The Berhu function is the sum of its distance term and `σ[[-1,1]]`. -/
theorem berhuFunction_eq_add_berhuMoreauPart_and_supportFunction (ρ : PosReal) :
    (berhuFunction ρ).asEReal =
      (berhuMoreauPart ρ).asEReal + σ[Set.Icc (-1 : ℝ) 1] := by
  have hρ : 0 < (ρ : ℝ) := ρ.2
  funext ξ
  change ((berhuFunctionReal ρ ξ : ℝ) : EReal) =
    ((berhuMoreauPartReal ρ ξ : ℝ) : EReal) + σ[Set.Icc (-1 : ℝ) 1] ξ
  rw [supportFunction_Icc_neg_one_one_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    berhuFunctionReal, berhuMoreauPartReal, infDist_berhuInterval]
  split_ifs with hξ
  · rw [max_eq_left (by linarith), ← sq_abs ξ]
    field_simp
    ring
  · rw [max_eq_right (by linarith [not_lt.1 hξ])]
    simp

/-- The `Γ₀(ℝ)` representative of the Berhu decomposition uses `properIoi σ[[-1,1]]`. -/
theorem berhuFunction_eq_add_berhuMoreauPart_and_supportFunction_properIoi (ρ : PosReal) :
    berhuFunction ρ =
      berhuMoreauPart ρ +
        properIoi (σ[Set.Icc (-1 : ℝ) 1])
          (isProper_supportFunction_of_nonempty
            (Set.Icc (-1 : ℝ) 1)
            (Set.nonempty_Icc.2 (by norm_num))) :=
  funext fun ξ ↦ Subtype.ext
    (congrFun (berhuFunction_eq_add_berhuMoreauPart_and_supportFunction ρ) ξ)

/-- The Berhu function belongs to `Γ₀(ℝ)`. -/
theorem berhuFunction_mem_gammaZero (ρ : PosReal) :
    berhuFunction ρ ∈ Γ₀(ℝ) := by
  rw [berhuFunction_eq_add_berhuMoreauPart_and_supportFunction_properIoi]
  exact add_supportFunction_Icc_mem_gammaZero_of_zero_mem_effectiveDomain
    (berhuMoreauPart_mem_gammaZero ρ) (by norm_num)
    (interior_subset (zero_mem_interior_effectiveDomain_berhuMoreauPart ρ))

/-- Helper for Example 24.55: equal functions have equal proximity operators, whatever proofs of
membership in `Γ₀(ℝ)` are used. -/
private theorem proximityOperator_eq_of_eq {f g : ℝ → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(ℝ))
    (hg : g ∈ Γ₀(ℝ)) (hfg : f = g) : Prox[f, hf] = Prox[g, hg] := by
  subst hfg
  rfl

/-- The Berhu proximal map factors as `Prox_ψ ∘ soft_[-1,1]`. -/
theorem prox_berhuFunction_eq_prox_berhuMoreauPart_comp_intervalSoftThresholder
    (ρ : PosReal) :
    Prox[berhuFunction ρ, berhuFunction_mem_gammaZero ρ] =
      Prox[berhuMoreauPart ρ, berhuMoreauPart_mem_gammaZero ρ] ∘
        intervalSoftThresholder (-1 : ℝ) 1 := by
  rw [← proximityOperator_add_supportFunction_Icc_eq_proximityOperator_comp_intervalSoftThresholder
    (berhuMoreauPart_mem_gammaZero ρ) (by norm_num : (-1 : ℝ) ≤ 1)
    (zero_mem_interior_effectiveDomain_berhuMoreauPart ρ) (hasDerivAt_berhuMoreauPart_zero ρ)]
  exact proximityOperator_eq_of_eq (berhuFunction_mem_gammaZero ρ)
    (add_supportFunction_Icc_mem_gammaZero_of_zero_mem_effectiveDomain
      (berhuMoreauPart_mem_gammaZero ρ) (by norm_num)
      (interior_subset (zero_mem_interior_effectiveDomain_berhuMoreauPart ρ)))
    (berhuFunction_eq_add_berhuMoreauPart_and_supportFunction_properIoi ρ)

/-- Helper for Example 24.55: every positively scaled proximity operator of the indicator of
`[-ρ,ρ]` is the projection onto that interval. -/
private theorem scaledProx_indicator_berhuInterval (ρ γ : PosReal) :
    Prox[γ, ι[berhuInterval ρ], indicator_berhuInterval_mem_gammaZero ρ] =
      berhuIntervalProjection ρ := by
  have hsmul : (γ • ι[berhuInterval ρ] : ℝ → Set.Ioi (⊥ : EReal)) = ι[berhuInterval ρ] := by
    funext y
    apply Subtype.ext
    rw [posReal_smul_apply]
    by_cases hy : y ∈ berhuInterval ρ
    · simp [indicator_apply, hy]
    · simp [indicator_apply, hy, EReal.coe_mul_top_of_pos γ.2]
  exact (proximityOperator_eq_of_eq
    (smul_mem_gammaZero _ (indicator_berhuInterval_mem_gammaZero ρ) γ)
    (indicator_berhuInterval_mem_gammaZero ρ) hsmul).trans
      (example_24_34_1_proximityOperator_indicator_Icc_eq_projIcc _)

/-- Example 24.55 (2): for `C = [-ρ, ρ]` and `ψ(ξ) = d(ξ, C)^2 / (2ρ)`, the proximity operator
of `ψ` is `Id + (1 / (ρ + 1)) (P_C - Id)` on `ℝ`. -/
theorem prox_berhuMoreauPart_eq_affine_projection (ρ : PosReal) :
    Prox[berhuMoreauPart ρ, berhuMoreauPart_mem_gammaZero ρ] =
      fun ξ : ℝ ↦
        ξ + (((ρ + 1 : PosReal) : ℝ)⁻¹) * (berhuIntervalProjection ρ ξ - ξ) := by
  funext ξ
  -- Apply Proposition 24.8 (7) to the indicator, with parameters `γ = 1` and `μ = ρ`.
  have hprox := prox_moreauEnvelope_eq_add_scaled_residual
    (indicator_berhuInterval_mem_gammaZero ρ) 1 ρ ξ
  rw [scaledProx_indicator_berhuInterval] at hprox
  have hone : Prox[(1 : PosReal), properIoi ({}^[ρ] ι[berhuInterval ρ])
        (moreauEnvelope_isProper_of_mem_gammaZero (indicator_berhuInterval_mem_gammaZero ρ) ρ),
      moreauEnvelope_mem_gammaZero (indicator_berhuInterval_mem_gammaZero ρ) ρ] =
      Prox[berhuMoreauPart ρ, berhuMoreauPart_mem_gammaZero ρ] :=
    proximityOperator_eq_of_eq
      (smul_mem_gammaZero _
        (moreauEnvelope_mem_gammaZero (indicator_berhuInterval_mem_gammaZero ρ) ρ) 1)
      (berhuMoreauPart_mem_gammaZero ρ)
      ((one_smul PosReal _).trans (properIoi_indicatorMoreauEnvelope_eq_berhuMoreauPart ρ))
  rw [hone] at hprox
  rw [hprox, smul_eq_mul, posReal_coe_one, one_mul]
  have hcoe : ((1 + ρ : PosReal) : ℝ) = ((ρ + 1 : PosReal) : ℝ) := add_comm (1 : ℝ) (ρ : ℝ)
  rw [hcoe]

/-- Example 24.55 (3): the Berhu proximal map is `ρ ξ / (ρ + 1)` on `ρ + 1 < |ξ|`,
`ξ - sign ξ` on `1 < |ξ| ≤ ρ + 1`, and `0` on `|ξ| ≤ 1`. -/
theorem prox_berhuFunction_eq_piecewise (ρ : PosReal) :
    Prox[berhuFunction ρ, berhuFunction_mem_gammaZero ρ] =
      fun ξ : ℝ ↦
        if (ρ : ℝ) + 1 < |ξ| then
          ((ρ : ℝ) * ξ) / (((ρ + 1 : PosReal) : ℝ))
        else if 1 < |ξ| then
          ξ - Real.sign ξ
        else
          0 := by
  have hρ : 0 < (ρ : ℝ) := ρ.2
  have hcoe : ((ρ + 1 : PosReal) : ℝ) = (ρ : ℝ) + 1 := rfl
  have hden : 0 < (ρ : ℝ) + 1 := by linarith
  funext ξ
  rw [prox_berhuFunction_eq_prox_berhuMoreauPart_comp_intervalSoftThresholder,
    prox_berhuMoreauPart_eq_affine_projection, Function.comp_apply, berhuIntervalProjection,
    projIcc_eq_piecewise, hcoe]
  -- Beta-reduce, then follow the three branches of the soft thresholder.
  simp only [intervalSoftThresholder, Set.mem_Icc]
  rcases lt_trichotomy (1 : ℝ) |ξ| with hξ | hξ | hξ
  · rcases le_total 0 ξ with h0 | h0
    · -- `ξ > 1`: the thresholded point is `ξ - 1`.
      rw [abs_of_nonneg h0] at hξ ⊢
      rw [if_neg (by linarith), if_neg (by rintro ⟨-, h⟩; linarith), if_neg (by linarith),
        Real.sign_of_pos (by linarith)]
      by_cases hbig : (ρ : ℝ) + 1 < ξ
      · rw [if_neg (by rintro ⟨-, h⟩; linarith), if_pos hbig]
        field_simp
        ring
      · rw [if_pos ⟨by linarith, by linarith⟩, if_neg hbig, if_pos hξ]
        ring
    · -- `ξ < -1`: the thresholded point is `ξ + 1`.
      rw [abs_of_nonpos h0] at hξ ⊢
      rw [if_pos (by linarith), Real.sign_of_neg (by linarith)]
      by_cases hbig : (ρ : ℝ) + 1 < -ξ
      · rw [if_pos (by linarith), if_pos hbig]
        field_simp
        ring
      · rw [if_neg (by linarith), if_pos ⟨by linarith, by linarith⟩, if_neg hbig, if_pos hξ]
        ring
  all_goals
    -- `|ξ| ≤ 1`: the thresholded point is `0`, which the projection fixes.
    have hle : |ξ| ≤ 1 := by linarith
    have hbound := abs_le.1 hle
    rw [if_neg (by linarith [hbound.1]), if_pos hbound, if_neg (by linarith),
      if_pos ⟨by linarith, hρ.le⟩, if_neg (by linarith), if_neg (by linarith)]
    ring

end

end ERealFunction
