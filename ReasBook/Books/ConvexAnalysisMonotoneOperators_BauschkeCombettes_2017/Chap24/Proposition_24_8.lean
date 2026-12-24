/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Remark_12_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Definition_13_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Proposition_15_7
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.Theorem_15_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44

open scoped InnerProductSpace Pointwise

universe u

namespace ERealFunction

open InfimalConvolutionRegularity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proposition 16.44 for the scaled proximity operator: `p = Prox_(γ f) x` exactly when
`γ⁻¹ (x - p)` is a subgradient of `f` at `p`. -/
theorem eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (γ : PosReal) (x p : H) :
    p = Prox[γ, f, hf] x ↔ (γ : ℝ)⁻¹ • (x - p) ∈ (∂ f) p := by
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (smul_mem_gammaZero f hf γ) x p).trans ?_
  rw [subdifferential_posReal_smul_eq_smul]
  exact Set.mem_smul_set_iff_inv_smul_mem₀ γ.2.ne' _ _

omit [CompleteSpace H] in
/-- Helper for Proposition 24.8: a function in `Γ₀(H)` is finite where it has a subgradient. -/
private theorem exists_coe_eq_of_mem_subdifferential
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {p u : H} (hu : u ∈ (∂ f) p) :
    ∃ r : ℝ, (f p : EReal) = (r : EReal) := by
  have htop : (f p : EReal) ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy⟩ := hf.2.nonempty
    have hle : ((⟪y - p, u⟫_ℝ : ℝ) : EReal) + (f p : EReal) ≤ (f y : EReal) :=
      (mem_subdifferential_iff f p u).1 hu y
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hle
    exact (mem_effectiveDomain_iff.1 hy).ne (top_le_iff.1 hle)
  exact ⟨_, (EReal.coe_toReal htop (f p).2.ne').symm⟩

omit [CompleteSpace H] in
/-- Helper for Proposition 24.8: an everywhere finite function with a subgradient at every point
belongs to `Γ₀(H)`. -/
private theorem mem_gammaZero_of_forall_exists_mem_subdifferential
    {g : H → Set.Ioi (⊥ : EReal)} (hfin : ∀ x, ∃ r : ℝ, (g x : EReal) = (r : EReal))
    (hsub : ∀ x, ∃ u : H, u ∈ (∂ g) x) : g ∈ Γ₀(H) := by
  have hline : ∀ x : H, ∀ r : ℝ, (g x : EReal) = (r : EReal) →
      ∃ u : H, ∀ y : H, ((⟪y - x, u⟫_ℝ + r : ℝ) : EReal) ≤ (g y : EReal) := by
    intro x r hr
    obtain ⟨u, hu⟩ := hsub x
    refine ⟨u, fun y ↦ ?_⟩
    rw [EReal.coe_add, ← hr]
    exact (mem_subdifferential_iff g x u).1 hu y
  rw [mem_gammaZero_iff]
  refine ⟨fun x a ha ↦ ?_, ?_, subset_rfl, fun x _ y _ a ha0 ha1 ↦ ?_⟩
  · -- Near `x`, the exact affine minorant at `x` already exceeds every `a < g x`.
    obtain ⟨r, hr⟩ := hfin x
    obtain ⟨u, hu⟩ := hline x r hr
    have hcont : Continuous fun y : H ↦ ((⟪y - x, u⟫_ℝ + r : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have hlt : a < ((⟪x - x, u⟫_ℝ + r : ℝ) : EReal) := by
      rw [sub_self, inner_zero_left, zero_add, ← hr]
      exact ha
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    exact hy.trans_le (hu y)
  · obtain ⟨r, hr⟩ := hfin 0
    exact ⟨0, mem_effectiveDomain_iff.2 (hr ▸ EReal.coe_lt_top r)⟩
  · -- Average the affine minorant at the convex combination.
    obtain ⟨r, hr⟩ := hfin (a • x + (1 - a) • y)
    obtain ⟨u, hu⟩ := hline _ r hr
    obtain ⟨rx, hrx⟩ := hfin x
    obtain ⟨ry, hry⟩ := hfin y
    have hx := hu x
    have hy := hu y
    rw [hrx, EReal.coe_le_coe_iff] at hx
    rw [hry, EReal.coe_le_coe_iff] at hy
    have hzero : a * ⟪x - (a • x + (1 - a) • y), u⟫_ℝ +
        (1 - a) * ⟪y - (a • x + (1 - a) • y), u⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
      have : a • (x - (a • x + (1 - a) • y)) + (1 - a) • (y - (a • x + (1 - a) • y)) = 0 := by
        module
      rw [this, inner_zero_left]
    have hreal : r ≤ a * rx + (1 - a) * ry := by
      have h1 := mul_le_mul_of_nonneg_left hx ha0.le
      have h2 := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ha1.le)
      linarith
    rw [hr, hrx, hry]
    exact_mod_cast hreal

omit [CompleteSpace H] in
/-- Helper for Proposition 24.8: adding a finite function `s` adds its subgradients. -/
private theorem add_mem_subdifferential_add_toEReal
    {f : H → Set.Ioi (⊥ : EReal)} {s : H → ℝ} {p v w : H}
    (hv : v ∈ (∂ f) p) (hw : ∀ y : H, ⟪y - p, w⟫_ℝ + s p ≤ s y) :
    v + w ∈ (∂ (f + s.toEReal)) p := by
  rw [mem_subdifferential_iff]
  intro y
  change ((⟪y - p, v + w⟫_ℝ : ℝ) : EReal) + ((f p : EReal) + ((s p : ℝ) : EReal)) ≤
    (f y : EReal) + ((s y : ℝ) : EReal)
  rw [inner_add_right, EReal.coe_add, add_add_add_comm, ← EReal.coe_add ⟪y - p, w⟫_ℝ]
  exact add_le_add ((mem_subdifferential_iff f p v).1 hv y) (EReal.coe_le_coe_iff.2 (hw y))

omit [CompleteSpace H] in
/-- Helper for Proposition 24.8: translation moves subgradients along with the point. -/
private theorem mem_subdifferential_translateSub
    {f : H → Set.Ioi (⊥ : EReal)} {q u : H} (z : H) (hu : u ∈ (∂ f) q) :
    u ∈ (∂ (fun y : H ↦ f (y - z))) (z + q) := by
  rw [mem_subdifferential_iff]
  intro y
  have hle : ((⟪y - z - q, u⟫_ℝ : ℝ) : EReal) + (f q : EReal) ≤ (f (y - z) : EReal) :=
    (mem_subdifferential_iff f q u).1 hu (y - z)
  change ((⟪y - (z + q), u⟫_ℝ : ℝ) : EReal) + (f (z + q - z) : EReal) ≤ (f (y - z) : EReal)
  rwa [add_sub_cancel_left, ← sub_sub]

omit [CompleteSpace H] in
/-- Helper for Proposition 24.8: a subgradient relation for `f` is inverted by `f∗`. -/
private theorem mem_subdifferential_gammaZeroConjugate_of_mem
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {q u : H} (hu : u ∈ (∂ f) q) :
    q ∈ (∂ (f∗[hf])) u := by
  obtain ⟨r, hr⟩ := exists_coe_eq_of_mem_subdifferential hf hu
  -- The supremum defining `f∗ u` is attained at `q`.
  have hle : conjugate f.asEReal u ≤ ((⟪q, u⟫_ℝ - r : ℝ) : EReal) := by
    rw [conjugate_apply]
    refine iSup_le fun y ↦ ?_
    have hy : ((⟪y - q, u⟫_ℝ + r : ℝ) : EReal) ≤ (f y : EReal) := by
      rw [EReal.coe_add, ← hr]
      exact (mem_subdifferential_iff f q u).1 hu y
    refine (EReal.sub_le_sub le_rfl hy).trans ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, inner_sub_left]
    linarith
  rw [mem_subdifferential_iff]
  intro v
  have hge : ((⟪q, v⟫_ℝ - r : ℝ) : EReal) ≤ conjugate f.asEReal v := by
    rw [conjugate_apply]
    refine le_trans (le_of_eq ?_) (le_iSup _ q)
    rw [Function.asEReal_apply, hr, ← EReal.coe_sub]
  calc
    ((⟪v - u, q⟫_ℝ : ℝ) : EReal) + conjugate f.asEReal u ≤
        ((⟪v - u, q⟫_ℝ : ℝ) : EReal) + ((⟪q, u⟫_ℝ - r : ℝ) : EReal) := add_le_add le_rfl hle
    _ = ((⟪q, v⟫_ℝ - r : ℝ) : EReal) := by
      rw [← EReal.coe_add, inner_sub_left, real_inner_comm q v, real_inner_comm q u]
      congr 1
      ring
    _ ≤ conjugate f.asEReal v := hge

omit [CompleteSpace H] in
/-- Helper for Proposition 24.8: adding a finite continuous convex function stays in `Γ₀(H)`. -/
private theorem add_toEReal_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {s : H → ℝ} (hcont : Continuous s)
    (hconv : _root_.ConvexOn ℝ Set.univ s) : f + s.toEReal ∈ Γ₀(H) := by
  refine pointwiseAdd_mem_gammaZero f s.toEReal hf
    (real_toEReal_mem_gammaZero_of_continuous_convexOn_univ s hcont hconv) ?_
  obtain ⟨x, hx⟩ := hf.2.nonempty
  exact ⟨x, hx, by rw [Function.effectiveDomain_toEReal]; trivial⟩

/-- The affine-quadratic perturbation
`f + (α / 2) ‖· - z‖² + ⟪·, u⟫ + β`
from Proposition 24.8 (1). -/
noncomputable def affineQuadraticTilt
    (f : H → Set.Ioi (⊥ : EReal)) (z u : H) (α : NNReal) (β : ℝ) :
    H → Set.Ioi (⊥ : EReal) :=
  f
    + (fun y : H ↦ ((α : ℝ) / 2) * ‖y - z‖ ^ 2).toEReal
    + (fun y : H ↦ ⟪y, u⟫_ℝ).toEReal
    + (fun _ : H ↦ β).toEReal

/-- The translate `τ_z f` from Proposition 24.8 (2), written pointwise as `y ↦ f (y - z)`,
again belongs to `Γ₀(H)`. -/
theorem translateSub_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (z : H) :
    (fun y : H ↦ f (y - z)) ∈ Γ₀(H) := by
  simpa [sub_eq_add_neg] using
    ERealFunction.translate_mem_gammaZero f hf (-z)

/-- The translated-linear perturbation `τ_z f - ⟪·, z⟫` from Proposition 24.8 (3). -/
noncomputable def translateSubInner (f : H → Set.Ioi (⊥ : EReal)) (z : H) :
    H → Set.Ioi (⊥ : EReal) :=
  (fun y : H ↦ f (y - z)) + (fun y : H ↦ -⟪y, z⟫_ℝ).toEReal

/-- The affine homothetic precomposition `y ↦ f (μ • y - z)` from Proposition 24.8 (5). -/
def affineHomothetyPrecomp (f : H → Set.Ioi (⊥ : EReal)) (μ : ℝ) (z : H) :
    H → Set.Ioi (⊥ : EReal) :=
  fun y : H ↦ f (μ • y - z)

/-- The affine-quadratic perturbation used in Proposition 24.8 (1) again belongs to `Γ₀(H)`. -/
theorem affineQuadraticTilt_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (z u : H) (α : NNReal) (β : ℝ) :
    affineQuadraticTilt f z u α β ∈ Γ₀(H) := by
  refine add_toEReal_mem_gammaZero (add_toEReal_mem_gammaZero (add_toEReal_mem_gammaZero hf
    (by fun_prop) ?_) (by fun_prop) ?_) continuous_const (convexOn_const β convex_univ)
  · -- The quadratic term is a nonnegative multiple of the square of a convex function.
    have hnorm : _root_.ConvexOn ℝ Set.univ fun y : H ↦ ‖y - z‖ := by
      simpa [Function.comp_def, sub_eq_add_neg] using
        (convexOn_norm (E := H) convex_univ).translate_left (-z)
    exact (hnorm.pow (fun _ _ ↦ norm_nonneg _) 2).smul (by positivity : 0 ≤ (α : ℝ) / 2)
  · refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]

/-- The translated-linear perturbation from Proposition 24.8 (3) again belongs to `Γ₀(H)`. -/
theorem translateSubInner_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (z : H) :
    translateSubInner f z ∈ Γ₀(H) := by
  refine add_toEReal_mem_gammaZero (translateSub_mem_gammaZero hf z) (by fun_prop) ?_
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
  simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
  ring

/-- Precomposing by an invertible operator whose inverse is its adjoint preserves `Γ₀(H)`. -/
theorem comp_invertible_adjoint_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (L : H →L[ℝ] H) (hL : L.IsInvertible) (hLadj : L.inverse = L.adjoint) :
    f ∘ L ∈ Γ₀(H) := by
  obtain ⟨e, rfl⟩ := hL
  exact mem_gammaZero_comp_continuousLinearEquiv hf e

/-- The affine homothetic precomposition from Proposition 24.8 (5) again belongs to `Γ₀(H)`. -/
theorem affineHomothetyPrecomp_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {μ : ℝ} (hμ : μ ≠ 0) (z : H) :
    affineHomothetyPrecomp f μ z ∈ Γ₀(H) :=
  mem_gammaZero_comp_continuousLinearEquiv (translateSub_mem_gammaZero hf z)
    (ContinuousLinearEquiv.smulLeft (Units.mk0 μ hμ) : H ≃L[ℝ] H)

/-- Helper for Proposition 24.8: the Moreau envelope is finite, with the value from Remark 12.24. -/
private theorem exists_moreauEnvelope_eq_coe
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (μ : PosReal) (x : H) :
    ∃ r : ℝ, (f (Prox[μ, f, hf] x) : EReal) = (r : EReal) ∧
      ({}^[μ] f) x =
        ((r + ‖x - Prox[μ, f, hf] x‖ ^ 2 / (2 * (μ : ℝ)) : ℝ) : EReal) := by
  obtain ⟨r, hr⟩ := exists_coe_eq_of_mem_subdifferential hf
    ((eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf μ x _).1 rfl)
  refine ⟨r, hr, ?_⟩
  rw [moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero f hf μ x, hr, EReal.coe_add]

/-- The Moreau envelope `{}^[μ] f` of a function `f ∈ Γ₀(H)` is proper. -/
theorem moreauEnvelope_isProper_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (μ : PosReal) :
    IsProper ({}^[μ] f) := by
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · obtain ⟨r, -, hr⟩ := exists_moreauEnvelope_eq_coe hf μ x
    rw [hr]
    exact EReal.coe_ne_bot _
  · obtain ⟨r, -, hr⟩ := exists_moreauEnvelope_eq_coe hf μ 0
    rw [mem_dom_iff_ne_top, hr]
    exact EReal.coe_ne_top _

/-- Helper for Proposition 24.8: `μ⁻¹ (x - Prox_(μ f) x)` is a subgradient of the Moreau envelope
`{}^[μ] f` at `x`. -/
private theorem inv_smul_sub_prox_mem_subdifferential_moreauEnvelope
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (μ : PosReal) (x : H) :
    (μ : ℝ)⁻¹ • (x - Prox[μ, f, hf] x) ∈
      (∂ (properIoi ({}^[μ] f) (moreauEnvelope_isProper_of_mem_gammaZero hf μ))) x := by
  have hμ : 0 < (μ : ℝ) := μ.2
  obtain ⟨r, hr, hx⟩ := exists_moreauEnvelope_eq_coe hf μ x
  have hsub := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf μ x _).1 rfl
  generalize Prox[μ, f, hf] x = p at hr hx hsub ⊢
  rw [mem_subdifferential_iff]
  intro y
  change ((⟪y - x, (μ : ℝ)⁻¹ • (x - p)⟫_ℝ : ℝ) : EReal) + ({}^[μ] f) x ≤ ({}^[μ] f) y
  rw [hx, moreauEnvelope_apply, ← EReal.coe_add]
  refine le_iInf fun w ↦ ?_
  -- Compare with the affine minorant of `f` at `p`, and complete the square.
  have hw : ((⟪w - p, (μ : ℝ)⁻¹ • (x - p)⟫_ℝ + r : ℝ) : EReal) ≤ (f w : EReal) := by
    rw [EReal.coe_add, ← hr]
    exact (mem_subdifferential_iff f p _).1 hsub w
  refine le_trans ?_ (add_le_add hw le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsplit : ⟪y - x, (μ : ℝ)⁻¹ • (x - p)⟫_ℝ = ⟪w - p, (μ : ℝ)⁻¹ • (x - p)⟫_ℝ +
      (μ : ℝ)⁻¹ * (⟪y - w, x - p⟫_ℝ - ‖x - p‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_left, ← real_inner_smul_right, ← inner_add_left]
    congr 1
    abel
  have hsq := norm_sub_sq_real (y - w) (x - p)
  have hnonneg : 0 ≤ (μ : ℝ)⁻¹ * ‖(y - w) - (x - p)‖ ^ 2 := by positivity
  have hhalf : ‖x - p‖ ^ 2 / (2 * (μ : ℝ)) = (μ : ℝ)⁻¹ * ‖x - p‖ ^ 2 / 2 := by
    field_simp
  have hhalf' : 1 / (2 * (μ : ℝ)) * ‖y - w‖ ^ 2 = (μ : ℝ)⁻¹ * ‖y - w‖ ^ 2 / 2 := by
    field_simp
  rw [hsplit, hhalf, hhalf']
  rw [hsq] at hnonneg
  linarith

/-- The Moreau envelope `{}^[μ] f` of a function `f ∈ Γ₀(H)` again belongs to `Γ₀(H)`. -/
theorem moreauEnvelope_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (μ : PosReal) :
    properIoi ({}^[μ] f) (moreauEnvelope_isProper_of_mem_gammaZero hf μ) ∈ Γ₀(H) :=
  mem_gammaZero_of_forall_exists_mem_subdifferential
    (fun x ↦ (exists_moreauEnvelope_eq_coe hf μ x).imp' _ fun _ hr ↦ hr.2)
    fun x ↦ ⟨_, inv_smul_sub_prox_mem_subdifferential_moreauEnvelope hf μ x⟩

/-- The shifted quadratic-minus-envelope function
`(2 μ)⁻¹ ‖·‖² - {}^[μ] f`
from Proposition 24.8 (8), viewed as an `EReal`-valued function before the canonical
Chapter 9 `properIoi` bridge. -/
noncomputable def shiftedQuadraticSubMoreauEnvelope
    (f : H → Set.Ioi (⊥ : EReal)) (μ : PosReal) :
    H → EReal :=
  fun y : H ↦ ((((1 / (2 * (μ : ℝ))) * ‖y‖ ^ 2 : ℝ) : EReal) - ({}^[μ] f) y)

/-- The canonical `]-∞,+∞]`-valued owner attached to the shifted quadratic-minus-envelope
function from Proposition 24.8 (8). -/
noncomputable def shiftedQuadraticSubMoreauEnvelopeIoi
    (f : H → Set.Ioi (⊥ : EReal)) (μ : PosReal)
    (hproper : IsProper (shiftedQuadraticSubMoreauEnvelope f μ)) :
    H → Set.Ioi (⊥ : EReal) :=
  properIoi (shiftedQuadraticSubMoreauEnvelope f μ) hproper

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Coercing the canonical `]-∞,+∞]`-valued owner for Proposition 24.8 (8) back to `EReal`
recovers the raw source formula. -/
@[simp] theorem shiftedQuadraticSubMoreauEnvelopeIoi_apply
    (f : H → Set.Ioi (⊥ : EReal)) (μ : PosReal)
    (hproper : IsProper (shiftedQuadraticSubMoreauEnvelope f μ)) (x : H) :
    (shiftedQuadraticSubMoreauEnvelopeIoi f μ hproper x : EReal) =
      shiftedQuadraticSubMoreauEnvelope f μ x :=
  rfl

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The canonical `EReal` coercion of the `]-∞,+∞]`-valued owner for Proposition 24.8 (8) is
exactly the raw source formula. -/
@[simp] theorem asEReal_shiftedQuadraticSubMoreauEnvelopeIoi
    (f : H → Set.Ioi (⊥ : EReal)) (μ : PosReal)
    (hproper : IsProper (shiftedQuadraticSubMoreauEnvelope f μ)) :
    (shiftedQuadraticSubMoreauEnvelopeIoi f μ hproper).asEReal =
      shiftedQuadraticSubMoreauEnvelope f μ :=
  rfl

/-- Helper for Proposition 24.8: the function from part (8) is finite everywhere. -/
private theorem exists_shiftedQuadraticSubMoreauEnvelope_eq_coe
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (μ : PosReal) (x : H) :
    ∃ r : ℝ, shiftedQuadraticSubMoreauEnvelope f μ x = (r : EReal) := by
  obtain ⟨r, -, hr⟩ := exists_moreauEnvelope_eq_coe hf μ x
  refine ⟨1 / (2 * (μ : ℝ)) * ‖x‖ ^ 2 - (r + ‖x - Prox[μ, f, hf] x‖ ^ 2 / (2 * (μ : ℝ))), ?_⟩
  rw [shiftedQuadraticSubMoreauEnvelope, hr, EReal.coe_sub]

/-- The shifted quadratic-minus-envelope function from Proposition 24.8 (8) is proper. -/
theorem shiftedQuadraticSubMoreauEnvelope_isProper
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (μ : PosReal) :
    IsProper (shiftedQuadraticSubMoreauEnvelope f μ) := by
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · obtain ⟨r, hr⟩ := exists_shiftedQuadraticSubMoreauEnvelope_eq_coe hf μ x
    rw [hr]
    exact EReal.coe_ne_bot _
  · obtain ⟨r, hr⟩ := exists_shiftedQuadraticSubMoreauEnvelope_eq_coe hf μ 0
    rw [mem_dom_iff_ne_top, hr]
    exact EReal.coe_ne_top _

/-- Helper for Proposition 24.8: `μ⁻¹ Prox_(μ f) x` is a subgradient at `x` of the function from
part (8). -/
private theorem inv_smul_prox_mem_subdifferential_shiftedQuadraticSubMoreauEnvelope
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (μ : PosReal) (x : H) :
    (μ : ℝ)⁻¹ • Prox[μ, f, hf] x ∈
      (∂ (shiftedQuadraticSubMoreauEnvelopeIoi f μ
        (shiftedQuadraticSubMoreauEnvelope_isProper hf μ))) x := by
  have hμ : 0 < (μ : ℝ) := μ.2
  rw [mem_subdifferential_iff]
  intro y
  obtain ⟨r, hr, hx⟩ := exists_moreauEnvelope_eq_coe hf μ x
  obtain ⟨r', -, hy⟩ := exists_moreauEnvelope_eq_coe hf μ y
  -- Bound the envelope at `y` by the value of its defining infimum at the proximal point of `x`.
  have hle : ({}^[μ] f) y ≤ (f (Prox[μ, f, hf] x) : EReal) +
      ((1 / (2 * (μ : ℝ)) * ‖y - Prox[μ, f, hf] x‖ ^ 2 : ℝ) : EReal) := by
    rw [moreauEnvelope_apply]
    exact iInf_le _ (Prox[μ, f, hf] x)
  generalize r' + ‖y - Prox[μ, f, hf] y‖ ^ 2 / (2 * (μ : ℝ)) = ey at hy
  generalize Prox[μ, f, hf] x = p at hr hx hle ⊢
  rw [hr, hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  change ((⟪y - x, (μ : ℝ)⁻¹ • p⟫_ℝ : ℝ) : EReal) + shiftedQuadraticSubMoreauEnvelope f μ x ≤
    shiftedQuadraticSubMoreauEnvelope f μ y
  rw [shiftedQuadraticSubMoreauEnvelope, shiftedQuadraticSubMoreauEnvelope, hx, hy,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff,
    real_inner_smul_right, inner_sub_left]
  have hxp := norm_sub_sq_real x p
  have hyp := norm_sub_sq_real y p
  have hscale : ∀ a : ℝ, 1 / (2 * (μ : ℝ)) * a = (μ : ℝ)⁻¹ * a / 2 := fun a ↦ by field_simp
  have hscale' : ‖x - p‖ ^ 2 / (2 * (μ : ℝ)) = (μ : ℝ)⁻¹ * ‖x - p‖ ^ 2 / 2 := by field_simp
  rw [hscale, hyp] at hle
  rw [hscale, hscale, hscale', hxp]
  linarith

/-- The canonical `]-∞,+∞]`-valued owner from Proposition 24.8 (8) belongs to `Γ₀(H)`. -/
theorem shiftedQuadraticSubMoreauEnvelope_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (μ : PosReal) :
    shiftedQuadraticSubMoreauEnvelopeIoi f μ
      (shiftedQuadraticSubMoreauEnvelope_isProper hf μ) ∈ Γ₀(H) :=
  mem_gammaZero_of_forall_exists_mem_subdifferential
    (exists_shiftedQuadraticSubMoreauEnvelope_eq_coe hf μ)
    fun x ↦ ⟨_, inv_smul_prox_mem_subdifferential_shiftedQuadraticSubMoreauEnvelope hf μ x⟩

/-- Proposition 24.8 (1): for
`g = f + (α / 2) ‖· - z‖² + ⟪·, u⟫ + β`,
the proximal point of `g` at `x` is the proximal point of `f` with the scaled parameter and
shifted input shown in the source formula. -/
theorem prox_affineQuadraticTilt_eq_prox_scaled_shift
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (x z u : H) (γ : PosReal) (α : NNReal) (β : ℝ) :
    let η : PosReal :=
      ⟨(γ : ℝ) * (α : ℝ) + 1,
        add_pos_of_nonneg_of_pos (mul_nonneg γ.2.le α.2) zero_lt_one⟩
    Prox[γ, affineQuadraticTilt f z u α β, affineQuadraticTilt_mem_gammaZero hf z u α β] x =
      Prox[γ * η⁻¹, f, hf]
        ((η : ℝ)⁻¹ • (x + (γ : ℝ) • (((α : ℝ) • z) - u))) := by
  intro η
  have hγ : 0 < (γ : ℝ) := γ.2
  have hηval : (η : ℝ) = (γ : ℝ) * (α : ℝ) + 1 := rfl
  have hη : 0 < (η : ℝ) := η.2
  have hcoe : ((γ * η⁻¹ : PosReal) : ℝ) = (γ : ℝ) * (η : ℝ)⁻¹ := rfl
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (affineQuadraticTilt_mem_gammaZero hf z u α β) γ x _).2 ?_
  have h := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf (γ * η⁻¹)
    ((η : ℝ)⁻¹ • (x + (γ : ℝ) • (((α : ℝ) • z) - u))) _).1 rfl
  generalize Prox[γ * η⁻¹, f, hf] ((η : ℝ)⁻¹ • (x + (γ : ℝ) • (((α : ℝ) • z) - u))) = p at h ⊢
  -- Add the gradients of the quadratic, linear and constant terms at `p`.
  have hquad : ∀ y : H, ⟪y - p, (α : ℝ) • (p - z)⟫_ℝ + ((α : ℝ) / 2) * ‖p - z‖ ^ 2 ≤
      ((α : ℝ) / 2) * ‖y - z‖ ^ 2 := by
    intro y
    have hsq := norm_add_sq_real (y - p) (p - z)
    rw [sub_add_sub_cancel] at hsq
    rw [hsq, real_inner_smul_right]
    nlinarith [mul_nonneg α.2 (sq_nonneg ‖y - p‖)]
  have hsum := add_mem_subdifferential_add_toEReal (add_mem_subdifferential_add_toEReal
    (add_mem_subdifferential_add_toEReal h (s := fun y : H ↦ ((α : ℝ) / 2) * ‖y - z‖ ^ 2) hquad)
    (s := fun y : H ↦ ⟪y, u⟫_ℝ) (w := u) fun y ↦ by rw [inner_sub_left]; linarith)
    (s := fun _ : H ↦ β) (w := 0) fun y ↦ by rw [inner_zero_right, zero_add]
  have hvec : (γ : ℝ)⁻¹ • (x - p) = ((γ * η⁻¹ : PosReal) : ℝ)⁻¹ •
      ((η : ℝ)⁻¹ • (x + (γ : ℝ) • (((α : ℝ) • z) - u)) - p) + (α : ℝ) • (p - z) + u + 0 := by
    rw [hcoe, hηval]
    rw [hηval] at hη
    match_scalars <;> field_simp <;> ring
  rw [hvec]
  exact hsum

/-- Proposition 24.8 (2): for the translate `g = τ_z f`, the proximal point satisfies
`Prox_(γ g) x = z + Prox_(γ f) (x - z)`. -/
theorem prox_translate_eq_add_prox_sub
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (γ : PosReal) (z x : H) :
    Prox[γ, (fun y : H ↦ f (y - z)), translateSub_mem_gammaZero hf z] x =
      z + Prox[γ, f, hf] (x - z) := by
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (translateSub_mem_gammaZero hf z) γ x _).2 ?_
  rw [← sub_sub]
  exact mem_subdifferential_translateSub z
    ((eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf γ (x - z) _).1 rfl)

/-- Proposition 24.8 (3): for `g = τ_z f - ⟪·, z⟫`, the proximal point satisfies
`Prox_(γ g) x = z + Prox_(γ f) (x + (γ - 1) z)`. For `γ = 1` this reads
`Prox_g x = z + Prox_f x`; the shift `(γ - 1) z` cannot be dropped for other values of `γ`. -/
theorem prox_translate_sub_inner_eq_add_prox
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (γ : PosReal) (z x : H) :
    Prox[γ, translateSubInner f z, translateSubInner_mem_gammaZero hf z] x =
      z + Prox[γ, f, hf] (x + ((γ : ℝ) - 1) • z) := by
  have hγ : 0 < (γ : ℝ) := γ.2
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (translateSubInner_mem_gammaZero hf z) γ x _).2 ?_
  have h := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf γ
    (x + ((γ : ℝ) - 1) • z) _).1 rfl
  generalize Prox[γ, f, hf] (x + ((γ : ℝ) - 1) • z) = q at h ⊢
  -- The linear term contributes the constant gradient `-z`.
  have hsum := add_mem_subdifferential_add_toEReal (mem_subdifferential_translateSub z h)
    (s := fun y : H ↦ -⟪y, z⟫_ℝ) (w := -z) fun y ↦ by
      rw [inner_neg_right, inner_sub_left]
      linarith
  have hvec : (γ : ℝ)⁻¹ • (x - (z + q)) =
      (γ : ℝ)⁻¹ • (x + ((γ : ℝ) - 1) • z - q) + -z := by
    match_scalars <;> first | ring1 | (field_simp; ring1)
  rw [hvec]
  exact hsum

/-- Proposition 24.8 (4): if `L` is invertible and `L⁻¹ = L*`, then for `g = f ∘ L` one has
`Prox_(γ g) x = L* (Prox_(γ f) (L x))`. -/
theorem prox_comp_invertible_adjoint_eq_adjoint_prox
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (γ : PosReal) (L : H →L[ℝ] H) (hL : L.IsInvertible) (hLadj : L.inverse = L.adjoint)
    (x : H) :
    Prox[γ, f ∘ L, comp_invertible_adjoint_mem_gammaZero hf L hL hLadj] x =
      L.adjoint (Prox[γ, f, hf] (L x)) := by
  obtain ⟨e, rfl⟩ := id hL
  have hadj : ∀ v : H, (e : H →L[ℝ] H).adjoint v = e.symm v := fun v ↦ by
    rw [← hLadj, ContinuousLinearMap.inverse_equiv]
    rfl
  -- `e` is an isometry, because its adjoint is its inverse.
  have hinner : ∀ a b : H, ⟪e a, e b⟫_ℝ = ⟪a, b⟫_ℝ := fun a b ↦ by
    have h := ContinuousLinearMap.adjoint_inner_right (e : H →L[ℝ] H) a (e b)
    rw [hadj, e.symm_apply_apply] at h
    exact h.symm
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (comp_invertible_adjoint_mem_gammaZero hf _ hL hLadj) γ x _).2 ?_
  have h := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf γ
    ((e : H →L[ℝ] H) x) _).1 rfl
  generalize Prox[γ, f, hf] ((e : H →L[ℝ] H) x) = q at h ⊢
  rw [hadj, mem_subdifferential_iff]
  intro y
  have hle : ((⟪e y - q, (γ : ℝ)⁻¹ • (e x - q)⟫_ℝ : ℝ) : EReal) + (f q : EReal) ≤
      (f (e y) : EReal) := (mem_subdifferential_iff f q _).1 h (e y)
  change ((⟪y - e.symm q, (γ : ℝ)⁻¹ • (x - e.symm q)⟫_ℝ : ℝ) : EReal) +
    (f (e (e.symm q)) : EReal) ≤ (f (e y) : EReal)
  rwa [← hinner, map_smul, map_sub, map_sub, e.apply_symm_apply]

/-- Proposition 24.8 (5): for `g = f (μ · - z)` with `μ ≠ 0`, the proximal point satisfies
`Prox_(γ g) x = μ⁻¹ (z + Prox_(γ μ² f) (μ x - z))`. -/
theorem prox_affineHomothetyPrecomp_eq_inv_smul_add_prox
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (γ : PosReal) {μ : ℝ} (hμ : μ ≠ 0) (z x : H) :
    let δ : PosReal := ⟨(γ : ℝ) * μ ^ (2 : ℕ), mul_pos γ.2 (sq_pos_of_ne_zero hμ)⟩
    Prox[γ, affineHomothetyPrecomp f μ z, affineHomothetyPrecomp_mem_gammaZero hf hμ z] x =
      (μ⁻¹ : ℝ) • (z + Prox[δ, f, hf] ((μ : ℝ) • x - z)) := by
  intro δ
  have hγ : 0 < (γ : ℝ) := γ.2
  have hδ : (δ : ℝ) = (γ : ℝ) * μ ^ 2 := rfl
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (affineHomothetyPrecomp_mem_gammaZero hf hμ z) γ x _).2 ?_
  have h := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf δ
    (μ • x - z) _).1 rfl
  generalize Prox[δ, f, hf] (μ • x - z) = q at h ⊢
  rw [mem_subdifferential_iff]
  intro y
  have hle : ((⟪μ • y - z - q, (δ : ℝ)⁻¹ • (μ • x - z - q)⟫_ℝ : ℝ) : EReal) + (f q : EReal) ≤
      (f (μ • y - z) : EReal) := (mem_subdifferential_iff f q _).1 h (μ • y - z)
  -- Both increments are `μ` times the increments at `μ⁻¹ (z + q)`.
  have hdiff : ∀ w : H, μ • w - z - q = μ • (w - μ⁻¹ • (z + q)) := fun w ↦ by
    rw [smul_sub, smul_inv_smul₀ hμ, sub_sub]
  have hpoint : μ • (μ⁻¹ • (z + q)) - z = q := by
    rw [smul_inv_smul₀ hμ, add_sub_cancel_left]
  change ((⟪y - μ⁻¹ • (z + q), (γ : ℝ)⁻¹ • (x - μ⁻¹ • (z + q))⟫_ℝ : ℝ) : EReal) +
    (f (μ • (μ⁻¹ • (z + q)) - z) : EReal) ≤ (f (μ • y - z) : EReal)
  rw [hdiff, hdiff, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hδ] at hle
  rw [hpoint, real_inner_smul_right]
  convert hle using 3
  field_simp

/-- Proposition 24.8 (6): for the reflection `g = fᵛ`, the proximal point satisfies
`Prox_(γ g) x = - Prox_(γ f) (-x)`. -/
theorem prox_reverse_eq_neg_prox_neg
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (γ : PosReal) (x : H) :
    Prox[
      γ,
      Function.reverse f,
      reverse_mem_gammaZero_of_mem_gammaZero hf
    ] x =
      -Prox[γ, f, hf] (-x) := by
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (reverse_mem_gammaZero_of_mem_gammaZero hf) γ x _).2 ?_
  have h := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf γ (-x) _).1 rfl
  generalize Prox[γ, f, hf] (-x) = q at h ⊢
  rw [mem_subdifferential_iff]
  intro y
  have hle : ((⟪-y - q, (γ : ℝ)⁻¹ • (-x - q)⟫_ℝ : ℝ) : EReal) + (f q : EReal) ≤
      (f (-y) : EReal) := (mem_subdifferential_iff f q _).1 h (-y)
  change ((⟪y - -q, (γ : ℝ)⁻¹ • (x - -q)⟫_ℝ : ℝ) : EReal) + (f (- -q) : EReal) ≤
    (f (-y) : EReal)
  rw [neg_neg]
  have hy : -y - q = -(y - -q) := by abel
  have hx : -x - q = -(x - -q) := by abel
  rwa [hy, hx, smul_neg, inner_neg_neg] at hle

/-- Proposition 24.8 (7): for the Moreau envelope `g = {}^[μ] f` with `μ ∈ ℝ_{++}`, the proximal
point satisfies the affine residual formula
`Prox_(γ g) x = x + (γ / (γ + μ)) (Prox_((γ + μ) f) x - x)`. -/
theorem prox_moreauEnvelope_eq_add_scaled_residual
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (γ μ : PosReal) (x : H) :
    Prox[
      γ,
      properIoi ({}^[μ] f) (moreauEnvelope_isProper_of_mem_gammaZero hf μ),
      moreauEnvelope_mem_gammaZero hf μ
    ] x =
      x +
        ((γ : ℝ) * (((γ + μ : PosReal) : ℝ)⁻¹)) •
          (Prox[γ + μ, f, hf] x - x) := by
  have hγ : 0 < (γ : ℝ) := γ.2
  have hμ : 0 < (μ : ℝ) := μ.2
  have hcoe : ((γ + μ : PosReal) : ℝ) = (γ : ℝ) + (μ : ℝ) := rfl
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (moreauEnvelope_mem_gammaZero hf μ) γ x _).2 ?_
  have h := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf (γ + μ) x _).1 rfl
  generalize Prox[γ + μ, f, hf] x = r at h ⊢
  rw [hcoe] at h ⊢
  -- `r` is also the proximal point of `μ f` at the candidate point.
  have hr : r = Prox[μ, f, hf] (x + ((γ : ℝ) * ((γ : ℝ) + (μ : ℝ))⁻¹) • (r - x)) := by
    refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf μ _ r).2 ?_
    convert h using 1
    match_scalars <;> field_simp <;> ring
  have hsub := inv_smul_sub_prox_mem_subdifferential_moreauEnvelope hf μ
    (x + ((γ : ℝ) * ((γ : ℝ) + (μ : ℝ))⁻¹) • (r - x))
  rw [← hr] at hsub
  convert hsub using 1
  match_scalars <;> field_simp <;> ring

/-- Proposition 24.8 (8): for
`g = (2 μ)⁻¹ ‖·‖² - {}^[μ] f`,
the proximal point satisfies
`Prox_(γ g) x = x - (γ / μ) Prox_((μ² / (μ + γ)) f) ((μ / (μ + γ)) x)`. -/
theorem prox_shiftedQuadraticSub_moreauEnvelope_eq_sub_scaled_prox
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (γ μ : PosReal) (x : H) :
    let δ : PosReal := μ * μ * (μ + γ)⁻¹
    Prox[
      γ,
      shiftedQuadraticSubMoreauEnvelopeIoi f μ (shiftedQuadraticSubMoreauEnvelope_isProper hf μ),
      shiftedQuadraticSubMoreauEnvelope_mem_gammaZero hf μ
    ] x =
      x -
        ((γ : ℝ) / (μ : ℝ)) •
          (Prox[δ, f, hf] (((μ : ℝ) / ((μ + γ : PosReal) : ℝ)) • x)) := by
  intro δ
  have hγ : 0 < (γ : ℝ) := γ.2
  have hμ : 0 < (μ : ℝ) := μ.2
  have hcoe : ((μ + γ : PosReal) : ℝ) = (μ : ℝ) + (γ : ℝ) := rfl
  have hδ : (δ : ℝ) = (μ : ℝ) * (μ : ℝ) * ((μ : ℝ) + (γ : ℝ))⁻¹ := rfl
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (shiftedQuadraticSubMoreauEnvelope_mem_gammaZero hf μ) γ x _).2 ?_
  have h := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf δ
    (((μ : ℝ) / ((μ + γ : PosReal) : ℝ)) • x) _).1 rfl
  generalize Prox[δ, f, hf] (((μ : ℝ) / ((μ + γ : PosReal) : ℝ)) • x) = q at h ⊢
  rw [hcoe, hδ] at h
  -- `q` is also the proximal point of `μ f` at the candidate point.
  have hq : q = Prox[μ, f, hf] (x - ((γ : ℝ) / (μ : ℝ)) • q) := by
    refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf μ _ q).2 ?_
    convert h using 1
    match_scalars <;> field_simp
    ring
  have hsub := inv_smul_prox_mem_subdifferential_shiftedQuadraticSubMoreauEnvelope hf μ
    (x - ((γ : ℝ) / (μ : ℝ)) • q)
  rw [← hq] at hsub
  convert hsub using 1
  rw [sub_sub_cancel, smul_smul]
  congr 1
  field_simp

/-- Proposition 24.8 (9): for `g = f*`, the proximal point satisfies
`Prox_(γ g) x = x - γ Prox_(γ⁻¹ f) (γ⁻¹ x)`. -/
theorem prox_conjugate_eq_sub_scaled_primal_prox
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (γ : PosReal) (x : H) :
    Prox[γ, f∗[hf], gammaZeroConjugate_mem_gammaZero hf] x =
      x - (γ : ℝ) • (Prox[(γ⁻¹ : PosReal), f, hf] ((γ : ℝ)⁻¹ • x)) := by
  have hγ : (γ : ℝ) ≠ 0 := γ.2.ne'
  have hcoe : ((γ⁻¹ : PosReal) : ℝ) = (γ : ℝ)⁻¹ := rfl
  symm
  refine (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential
    (gammaZeroConjugate_mem_gammaZero hf) γ x _).2 ?_
  have h := (eq_scaledProximityOperator_iff_inv_smul_sub_mem_subdifferential hf γ⁻¹
    ((γ : ℝ)⁻¹ • x) _).1 rfl
  generalize Prox[(γ⁻¹ : PosReal), f, hf] ((γ : ℝ)⁻¹ • x) = q at h ⊢
  rw [hcoe, inv_inv, smul_sub, smul_inv_smul₀ hγ] at h
  rw [sub_sub_cancel, inv_smul_smul₀ hγ]
  exact mem_subdifferential_gammaZeroConjugate_of_mem hf h

end ERealFunction
