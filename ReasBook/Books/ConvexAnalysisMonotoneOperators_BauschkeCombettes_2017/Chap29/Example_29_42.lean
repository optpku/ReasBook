/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Definition_1_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Remark_12_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Definition_29_40

open scoped Gradient InnerProductSpace

universe u

namespace ERealFunction

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A witness that `h` attains its minimum value `0` on the ambient space. -/
structure AttainsMinZero (h : H → Set.Ioi (⊥ : EReal)) where
  point : H
  isMinOn : IsMinOn h.asEReal Set.univ point
  eq_zero : (h point : EReal) = 0

variable (h : H → Set.Ioi (⊥ : EReal))

/-- An `AttainsMinZero` witness certifies that the ambient space is nonempty. -/
theorem attainsMinZero_nonempty (hmin : AttainsMinZero h) : Nonempty H :=
  ⟨hmin.point⟩

/-- `AttainsMinZero h` recovers the source-style attained minimum-zero hypothesis. -/
theorem AttainsMinZero.exists_isMinOn_eq_zero
    (hmin : AttainsMinZero h) :
    ∃ x, IsMinOn h.asEReal Set.univ x ∧ (h x : EReal) = 0 :=
  ⟨hmin.point, hmin.isMinOn, hmin.eq_zero⟩

/-- The unit Moreau regularization `g = h □ ((1 / 2) ‖·‖²)` attached to `h`. -/
def unitMoreauRegularization
    (h : H → Set.Ioi (⊥ : EReal)) : H → EReal :=
  {}^[(1 : PosReal)] h

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Evaluating `unitMoreauRegularization` at `x` just returns the unit Moreau envelope of `h`
at `x`. -/
@[simp] theorem unitMoreauRegularization_apply
    (h : H → Set.Ioi (⊥ : EReal)) (x : H) :
    unitMoreauRegularization h x = ({}^[(1 : PosReal)] h) x :=
  rfl

/-- The source real-valued power regularization `f = g^γ` from Example 29.42. -/
def moreauPowerRegularization
    (h : H → Set.Ioi (⊥ : EReal)) (γ : PosReal) : H → ℝ :=
  fun x ↦
    (unitMoreauRegularization h x).toReal ^ (γ : ℝ)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Evaluating `moreauPowerRegularization` at `x` raises the unit Moreau regularization of `h` to
the positive exponent `γ`. -/
@[simp] theorem moreauPowerRegularization_apply
    (h : H → Set.Ioi (⊥ : EReal)) (γ : PosReal) (x : H) :
    moreauPowerRegularization h γ x =
      (unitMoreauRegularization h x).toReal ^ (γ : ℝ) :=
  rfl

variable (γ : PosReal)

omit γ in
/-- Helper for Example 29.42: the scaled proximity operator with parameter `1` is `Prox_h`. -/
private lemma scaledProximityOperator_one {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H)) :
    Prox[(1 : PosReal), h, hh] = Prox[h, hh] := by
  unfold scaledProximityOperator
  congr 1
  exact one_smul _ _

/-- The real-valued unit Moreau envelope associated with `h`, viewed through the canonical
Chapter 12 `toReal` bridge. -/
theorem gradient_unitMoreauRegularization_toReal_eq_residual
    (hh : h ∈ Γ₀(H)) :
    ∇ (fun y : H ↦ (unitMoreauRegularization h y).toReal) =
      fun x ↦ x - Prox[h, hh] x := by
  funext x
  have h12 := congrFun
    (gradient_moreauEnvelope_toReal_eq_inv_smul_sub_scaledProximityOperator_of_mem_gammaZero
      h 1 hh) x
  rw [scaledProximityOperator_one hh] at h12
  refine h12.trans ?_
  change ((1 : ℝ))⁻¹ • (x - Prox[h, hh] x) = _
  rw [inv_one, one_smul]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Example 29.42: with minimum value `0`, the function `h` is nonnegative. -/
private lemma nonneg_of_attainsMinZero {h : H → Set.Ioi (⊥ : EReal)} (hmin : AttainsMinZero h)
    (x : H) : (0 : EReal) ≤ (h x : EReal) :=
  le_of_eq_of_le hmin.eq_zero.symm (isMinOn_univ_iff.1 hmin.isMinOn x)

/-- Helper for Example 29.42: `Prox_h x = x` exactly when `h` takes its minimum value `0` at `x`. -/
private lemma prox_eq_self_iff {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H))
    (hmin : AttainsMinZero h) (x : H) : Prox[h, hh] x = x ↔ (h x : EReal) = 0 := by
  rw [eq_comm, eq_proximityOperator_iff_sub_mem_subdifferential hh x x, sub_self]
  constructor
  · intro hsub
    have hle : ((⟪hmin.point - x, 0⟫_ℝ : ℝ) : EReal) + (h x : EReal) ≤ h hmin.point :=
      (mem_subdifferential_iff _ _ _).1 hsub hmin.point
    rw [inner_zero_right, EReal.coe_zero, zero_add, hmin.eq_zero] at hle
    exact le_antisymm hle (nonneg_of_attainsMinZero hmin x)
  · intro hx
    refine (mem_subdifferential_iff _ _ _).2 fun y ↦ ?_
    change ((⟪y - x, 0⟫_ℝ : ℝ) : EReal) + (h x : EReal) ≤ h y
    rw [inner_zero_right, EReal.coe_zero, zero_add, hx]
    exact nonneg_of_attainsMinZero hmin y

/-- Helper for Example 29.42: the unit Moreau envelope is a sum of two nonnegative reals. -/
private lemma unitMoreauRegularization_toReal_eq {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H))
    (hmin : AttainsMinZero h) (x : H) :
    ∃ r : ℝ, 0 ≤ r ∧ (h (Prox[h, hh] x) : EReal) = r ∧
      (unitMoreauRegularization h x).toReal = r + ‖x - Prox[h, hh] x‖ ^ 2 / 2 := by
  have hfin : (h (Prox[h, hh] x) : EReal) ≠ ⊤ := by
    intro htop
    have hle : ((⟪hmin.point - Prox[h, hh] x, x - Prox[h, hh] x⟫_ℝ : ℝ) : EReal) +
        (h (Prox[h, hh] x) : EReal) ≤ h hmin.point :=
      (mem_subdifferential_iff _ _ _).1
        ((eq_proximityOperator_iff_sub_mem_subdifferential hh x _).1 rfl) hmin.point
    rw [htop, hmin.eq_zero, EReal.coe_add_top] at hle
    exact absurd hle (not_le.2 EReal.zero_lt_top)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (h (Prox[h, hh] x) : EReal) = r :=
    ⟨_, (EReal.coe_toReal hfin (ne_of_gt (h _).2)).symm⟩
  refine ⟨r, ?_, hr, ?_⟩
  · have h0 := nonneg_of_attainsMinZero hmin (Prox[h, hh] x)
    rw [hr] at h0
    exact EReal.coe_nonneg.1 h0
  · have e := moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero h hh 1 x
    rw [scaledProximityOperator_one hh, hr] at e
    change (({}^[(1 : PosReal)] h) x).toReal = _
    rw [e, ← EReal.coe_add, EReal.toReal_coe]
    change r + ‖x - Prox[h, hh] x‖ ^ 2 / (2 * (1 : ℝ)) = _
    rw [mul_one]

/-- Helper for Example 29.42: the unit Moreau envelope vanishes where `h` does. -/
private lemma unitMoreauRegularization_toReal_eq_zero {h : H → Set.Ioi (⊥ : EReal)}
    (hh : h ∈ Γ₀(H)) (hmin : AttainsMinZero h) {x : H} (hx : (h x : EReal) = 0) :
    (unitMoreauRegularization h x).toReal = 0 := by
  obtain ⟨r, -, hr, he⟩ := unitMoreauRegularization_toReal_eq hh hmin x
  rw [(prox_eq_self_iff hh hmin x).2 hx] at hr he
  have hr0 : r = 0 := EReal.coe_eq_zero.1 (hr.symm.trans hx)
  rw [he, hr0, sub_self, norm_zero]
  norm_num

/-- Helper for Example 29.42: where `h` does not vanish, the proximal residual is nonzero and the
unit Moreau envelope is positive. -/
private lemma unitMoreauRegularization_toReal_pos {h : H → Set.Ioi (⊥ : EReal)}
    (hh : h ∈ Γ₀(H)) (hmin : AttainsMinZero h) {x : H} (hx : (h x : EReal) ≠ 0) :
    x - Prox[h, hh] x ≠ 0 ∧ 0 < (unitMoreauRegularization h x).toReal := by
  have hne : x - Prox[h, hh] x ≠ 0 := fun h0 ↦
    hx ((prox_eq_self_iff hh hmin x).1 (sub_eq_zero.1 h0).symm)
  obtain ⟨r, hr0, -, he⟩ := unitMoreauRegularization_toReal_eq hh hmin x
  have hnorm := norm_pos_iff.2 hne
  refine ⟨hne, ?_⟩
  rw [he]
  positivity

/-- Helper for Example 29.42: the power regularization is nonpositive exactly where `h` vanishes. -/
private lemma moreauPowerRegularization_nonpos_iff {h : H → Set.Ioi (⊥ : EReal)}
    (hh : h ∈ Γ₀(H)) (hmin : AttainsMinZero h) (x : H) :
    moreauPowerRegularization h γ x ≤ 0 ↔ (h x : EReal) = 0 := by
  rw [moreauPowerRegularization_apply]
  by_cases hx : (h x : EReal) = 0
  · rw [unitMoreauRegularization_toReal_eq_zero hh hmin hx, Real.zero_rpow (ne_of_gt γ.2)]
    exact ⟨fun _ ↦ hx, fun _ ↦ le_rfl⟩
  · have hpos := Real.rpow_pos_of_pos (unitMoreauRegularization_toReal_pos hh hmin hx).2 (γ : ℝ)
    exact ⟨fun h0 ↦ absurd h0 (not_le.2 hpos), fun h0 ↦ absurd h0 hx⟩

/-- The gradient field `γ g(x)^(γ-1) ∇g(x)` of `f = g^γ`, where `g` is the unit Moreau envelope of
`h`, inserted into the Example 29.42 Chapter 29 projector owner. -/
noncomputable def moreauPowerRegularizationGradient
    : H → H :=
  fun x ↦
    (((γ : ℝ) * (unitMoreauRegularization h x).toReal ^ ((γ : ℝ) - 1)) •
      (∇ (fun y : H ↦ (unitMoreauRegularization h y).toReal) x))

/-- Evaluating `moreauPowerRegularizationGradient` at `x` returns the Moreau-power residual field
used in Example 29.42. -/
@[simp] theorem moreauPowerRegularizationGradient_apply
    (x : H) :
    moreauPowerRegularizationGradient h γ x =
      (((γ : ℝ) * (unitMoreauRegularization h x).toReal ^ ((γ : ℝ) - 1)) •
        (∇ (fun y : H ↦ (unitMoreauRegularization h y).toReal) x)) :=
  rfl

/-- Example 29.42: the source-facing operator is the Chapter 29 differentiable subgradient
projector attached to `(moreauPowerRegularization h γ, 0)` and the Moreau-power gradient field. -/
noncomputable def moreauPowerSubgradientProjector
    : H → H :=
  fun x ↦
    if 0 < moreauPowerRegularization h γ x then
      x +
        (((0 : ℝ) - moreauPowerRegularization h γ x) /
            ‖moreauPowerRegularizationGradient h γ x‖ ^ 2) •
          moreauPowerRegularizationGradient h γ x
    else
      x

/-- Under the attained minimum-zero hypothesis from Example 29.42, `Argmin h` is exactly the
nonpositive level set of `moreauPowerRegularization h γ`. -/
theorem argmin_eq_lowerLevelSet_moreauPowerRegularization
    (hh : h ∈ Γ₀(H))
    (hmin : AttainsMinZero h) :
    Argmin h.asEReal =
      lowerLevelSet (moreauPowerRegularization h γ).toEReal.asEReal 0 := by
  ext x
  rw [mem_argmin_iff, isMinOn_univ_iff, mem_lowerLevelSet_iff]
  change (∀ y, (h x : EReal) ≤ h y) ↔
    ((moreauPowerRegularization h γ x : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff, moreauPowerRegularization_nonpos_iff γ hh hmin]
  exact ⟨fun hx ↦ le_antisymm ((hx hmin.point).trans_eq hmin.eq_zero)
      (nonneg_of_attainsMinZero hmin x),
    fun hx y ↦ hx.le.trans (nonneg_of_attainsMinZero hmin y)⟩

/-- On the zero lower-level-set branch, the Example 29.42 operator fixes `x`. -/
theorem moreauPowerSubgradientProjector_apply_of_mem_lowerLevelSet
    {x : H}
    (hx : x ∈ lowerLevelSet (moreauPowerRegularization h γ).toEReal.asEReal 0) :
    moreauPowerSubgradientProjector h γ x = x := by
  have hfx : moreauPowerRegularization h γ x ≤ 0 := by
    simpa [Function.toEReal_apply] using
      (mem_lowerLevelSet_iff (moreauPowerRegularization h γ).toEReal.asEReal 0 x).1 hx
  rw [moreauPowerSubgradientProjector, if_neg (not_lt.mpr hfx)]

/-- On the positive branch of `(29.73)`, the Example 29.42 piecewise proximal residual map is the
displayed explicit formula. -/
theorem moreauPowerSubgradientProjector_apply_of_pos
    (hh : h ∈ Γ₀(H))
    (hmin : AttainsMinZero h)
    {x : H} (hx : (0 : EReal) < (h x : EReal)) :
    moreauPowerSubgradientProjector h γ x =
      x -
        (((unitMoreauRegularization h x).toReal / (γ : ℝ) /
            ‖x - Prox[h, hh] x‖ ^ 2) • (x - Prox[h, hh] x)) := by
  obtain ⟨hr, hg⟩ := unitMoreauRegularization_toReal_pos hh hmin hx.ne'
  have hf : 0 < moreauPowerRegularization h γ x := by
    rw [moreauPowerRegularization_apply]
    exact Real.rpow_pos_of_pos hg _
  have hG : moreauPowerRegularizationGradient h γ x =
      ((γ : ℝ) * ((unitMoreauRegularization h x).toReal ^ (γ : ℝ) /
        (unitMoreauRegularization h x).toReal)) • (x - Prox[h, hh] x) := by
    rw [moreauPowerRegularizationGradient_apply, Real.rpow_sub_one hg.ne',
      congrFun (gradient_unitMoreauRegularization_toReal_eq_residual h hh) x]
  rw [moreauPowerSubgradientProjector, if_pos hf, hG, smul_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, sub_eq_add_neg x (_ • _), ← neg_smul]
  rw [moreauPowerRegularization_apply] at hf ⊢
  congr 2
  -- Compare the coefficients; `g ^ γ` cancels.
  have hγ : (γ : ℝ) ≠ 0 := ne_of_gt γ.2
  have hr' : ‖x - Prox[h, hh] x‖ ≠ 0 := norm_ne_zero_iff.2 hr
  have hg' := hg.ne'
  have hf' := hf.ne'
  field_simp
  ring

/-- On the minimizing branch of `(29.73)`, the Example 29.42 piecewise proximal residual map
fixes `x`. -/
theorem moreauPowerSubgradientProjector_apply_of_eq_zero
    (hh : h ∈ Γ₀(H))
    (hmin : AttainsMinZero h)
    {x : H} (hx : (h x : EReal) = 0) :
    moreauPowerSubgradientProjector h γ x = x := by
  rw [moreauPowerSubgradientProjector,
    if_neg (not_lt.2 ((moreauPowerRegularization_nonpos_iff γ hh hmin x).2 hx))]

/-- Under the attained minimum-zero hypothesis from Example 29.42, the fixed-point
set of `moreauPowerSubgradientProjector` is the zero lower level set of
`moreauPowerRegularization h γ`. -/
theorem moreauPowerSubgradientProjector_fixedPoints_eq_lowerLevelSet
    (hh : h ∈ Γ₀(H))
    (hmin : AttainsMinZero h) :
    Function.fixedPoints (moreauPowerSubgradientProjector h γ) =
      lowerLevelSet (moreauPowerRegularization h γ).toEReal.asEReal 0 := by
  ext x
  rw [Function.mem_fixedPoints_iff]
  refine ⟨fun hfix ↦ ?_, moreauPowerSubgradientProjector_apply_of_mem_lowerLevelSet h γ⟩
  by_contra hx
  have hne : (h x : EReal) ≠ 0 := fun h0 ↦ hx <| (mem_lowerLevelSet_iff _ _ _).2 <|
    EReal.coe_le_coe_iff.2 ((moreauPowerRegularization_nonpos_iff γ hh hmin x).2 h0)
  obtain ⟨hr, hg⟩ := unitMoreauRegularization_toReal_pos hh hmin hne
  -- Where `h` is positive, the operator moves `x` along the nonzero residual.
  rw [moreauPowerSubgradientProjector_apply_of_pos h γ hh hmin
    (lt_of_le_of_ne (nonneg_of_attainsMinZero hmin x) hne.symm), sub_eq_self, smul_eq_zero] at hfix
  have hcoeff : 0 < (unitMoreauRegularization h x).toReal / (γ : ℝ) /
      ‖x - Prox[h, hh] x‖ ^ 2 :=
    div_pos (div_pos hg γ.2) (pow_pos (norm_pos_iff.2 hr) 2)
  exact hfix.elim hcoeff.ne' hr

end

end ERealFunction
