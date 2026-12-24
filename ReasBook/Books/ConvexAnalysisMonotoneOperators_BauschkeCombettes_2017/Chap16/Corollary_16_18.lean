/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Fact_6_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_9
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap08.Definition_8_7
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Definition_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_17

open Set
open scoped InnerProductSpace Pointwise

universe u

namespace ERealFunction

section SubdifferentialContinuity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable (f : H → Set.Ioi (⊥ : EReal))

/-- Helper for Corollary 16 18: a point in the relative interior of the effective domain is a
continuity point of the finite-valued restriction of `f` to that domain. -/
lemma continuousAtOnEffectiveDomain_of_mem_relativeInterior_effectiveDomain
    (hconv : ConvexOn f (effectiveDomain f))
    {x : H} (hx_ri : x ∈ ri (effectiveDomain f)) :
    ContinuousAtOnEffectiveDomain f x := by
  let V : Submodule ℝ H := (_root_.affineSpan ℝ (effectiveDomain f)).direction
  let T : Set V := ((↑) : V → H) ⁻¹' (effectiveDomain f - ({x} : Set H))
  let φ : V →ᵃ[ℝ] H :=
    { toFun := fun v ↦ (v : H) + x
      linear := V.subtype
      map_vadd' := by
        intro p v
        change (((v + p : V) : H) + x) = (v : H) + (((p : V) : H) + x)
        simp [add_assoc] }
  let g : V → ℝ := fun v ↦ (f (φ v) : EReal).toReal
  have hx_dom : x ∈ effectiveDomain f := (Set.mem_relativeInterior_iff.mp hx_ri).1
  have hx_intrinsic : x ∈ intrinsicInterior ℝ (effectiveDomain f) := by
    -- Fact 6.14 identifies the source relative interior with the intrinsic interior.
    rw [← relativeInterior_eq_intrinsicInterior_of_finiteDimensional
      (ConvexOn.convex_effectiveDomain hconv)]
    exact hx_ri
  have hzero_int_T : (0 : V) ∈ interior T := by
    -- Fact 6.14 identifies intrinsic interior with interior in the translated direction chart.
    simpa [V, T] using
      (intrinsicInterior_mem_iff_zero_mem_interior_translated_direction_preimage
        (C := effectiveDomain f) hx_dom).mp hx_intrinsic
  have hconvV : _root_.ConvexOn ℝ (φ ⁻¹' effectiveDomain f) g := by
    -- Restrict the convex real representative of `f` to the translated direction chart.
    exact (ConvexOn.toReal_convexOn_effectiveDomain hconv).comp_affineMap φ
  have hzero_int : (0 : V) ∈ interior (φ ⁻¹' effectiveDomain f) := by
    -- The chart preimage is exactly the translated effective domain.
    have hset : φ ⁻¹' effectiveDomain f = T := by
      ext v
      simp only [T, φ, Set.mem_preimage, AffineMap.coe_mk, Set.mem_sub, Set.mem_singleton_iff]
      constructor
      · intro hv
        exact ⟨(v : H) + x, hv, x, rfl, by abel⟩
      · rintro ⟨y, hy, _, rfl, h⟩
        rw [← h, sub_add_cancel]
        exact hy
    rw [hset]
    exact hzero_int_T
  have hcontVWithin : ContinuousWithinAt g (interior (φ ⁻¹' effectiveDomain f)) (0 : V) := by
    -- Convex functions are continuous on the interior of their domain in the chart space.
    exact (_root_.ConvexOn.continuousOn_interior hconvV) 0 hzero_int
  have hcontV : ContinuousAt g (0 : V) := by
    -- Interior points give ordinary continuity because the interior is open.
    exact ContinuousWithinAt.continuousAt hcontVWithin (IsOpen.mem_nhds isOpen_interior hzero_int)
  have hyV_mem (y : effectiveDomain f) : y.1 - x ∈ V := by
    -- Every effective-domain point determines a translated direction vector.
    change y.1 - x ∈ (_root_.affineSpan ℝ (effectiveDomain f)).direction
    rw [direction_affineSpan]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ y.2 hx_dom
  let j : effectiveDomain f → V := fun y ↦ ⟨y.1 - x, hyV_mem y⟩
  have hcontJ : Continuous j := by
    -- The chart map on the effective-domain subtype is continuous.
    exact Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) hyV_mem
  have hjx : j ⟨x, hx_dom⟩ = 0 := by
    -- The base point `x` maps to the chart origin.
    apply Subtype.ext
    simp [j]
  have hcontRestrict :
      ContinuousAt
        ((effectiveDomain f).restrict (fun y : H ↦ (f y : EReal).toReal))
        ⟨x, hx_dom⟩ := by
    -- The restricted function is the chart representative composed with the chart map.
    have hcomp :
        (effectiveDomain f).restrict (fun y : H ↦ (f y : EReal).toReal) = g ∘ j := by
      funext y
      simp [Set.restrict, g, j, φ, sub_eq_add_neg]
    rw [hcomp]
    exact ContinuousAt.comp_of_eq hcontV hcontJ.continuousAt hjx
  refine ⟨hx_dom, ?_⟩
  -- Translate subtype continuity back to continuity within the effective domain.
  exact
    (continuousWithinAt_iff_continuousAt_restrict
      (fun y : H ↦ (f y : EReal).toReal) hx_dom).2 hcontRestrict

omit [FiniteDimensional ℝ H] in
/-- Helper for Corollary 16 18: a subgradient inequality produces a continuous affine minorant
with the same slope. -/
lemma hasContinuousAffineMinorantWithSlope_of_mem_subdifferential
    (hconv : ConvexOn f (effectiveDomain f))
    {x u : H} (hu : u ∈ (∂ f) x) :
    HasContinuousAffineMinorantWithSlope f.asEReal u := by
  have hdom : (effectiveDomain f).Nonempty := ConvexOn.nonempty hconv
  have hx_sub : x ∈ SetValuedOperator.dom (∂ f) := by
    -- The chosen subgradient witnesses that `x` lies in the subdifferential domain.
    rw [SetValuedOperator.mem_dom_iff]
    exact ⟨u, hu⟩
  have hx_dom : x ∈ effectiveDomain f :=
    subdifferential_domain_subset_effectiveDomain f hdom hx_sub
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hx_dom)
  have hx_bot : (f x : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  rw [mem_subdifferential_iff] at hu
  let η : ℝ := (f x : EReal).toReal - ⟪x, u⟫_ℝ
  refine ⟨η, ?_⟩
  intro y
  have hshift :
      (((⟪y, u⟫_ℝ + η : ℝ) : EReal)) =
        (⟪y - x, u⟫_ℝ : EReal) + (f x : EReal) := by
    -- Recenter the affine function from slope/intercept form to the subgradient form at `x`.
    have hshift_real :
        ⟪y, u⟫_ℝ + η = ⟪y - x, u⟫_ℝ + (f x : EReal).toReal := by
      dsimp [η]
      rw [inner_sub_left]
      ring
    calc
      (((⟪y, u⟫_ℝ + η : ℝ) : EReal)) =
          (((⟪y - x, u⟫_ℝ + (f x : EReal).toReal : ℝ) : EReal)) := by
            exact congrArg (fun t : ℝ ↦ (t : EReal)) hshift_real
      _ = (⟪y - x, u⟫_ℝ : EReal) +
            ((((f x : EReal).toReal : ℝ) : EReal)) := by
            rw [EReal.coe_add]
      _ = (⟪y - x, u⟫_ℝ : EReal) + (f x : EReal) := by
            rw [EReal.coe_toReal hx_top hx_bot]
  -- The subgradient inequality is exactly the desired affine minorant after the recentering.
  rw [hshift]
  exact hu y

-- Proof sketch: `effectiveDomain f` is nonempty and convex because `f` is convex on its
-- effective domain. Fact 6.14 then gives nonemptiness of the relative interior of this convex set
-- in finite dimension.
/-- Corollary 16 18 (1): clause (i). The relative interior of the effective domain of an
`]-∞,+∞]`-valued function that is convex on its effective domain is nonempty on a
finite-dimensional real Hilbert space. -/
theorem relativeInterior_effectiveDomain_nonempty_of_convexOn
    (hconv : ConvexOn f (effectiveDomain f))
    :
    (ri (effectiveDomain f)).Nonempty := by
  -- Fact 6.14 applies directly to the convex effective domain.
  exact relativeInterior_nonempty_of_finiteDimensional
    (ConvexOn.nonempty hconv) (ConvexOn.convex_effectiveDomain hconv)

-- Proof sketch: Corollary 8.41 yields local Lipschitz control, hence continuity of the finite
-- representative of `f`, at every point of `ri (effectiveDomain f)`. Proposition 16.17 then gives
-- a nonempty subdifferential at each such point.
/-- Corollary 16.18 (2): clause (i). Every point in the relative interior of the effective domain
of a function convex on its effective domain is a subdifferentiability point. -/
theorem relativeInterior_effectiveDomain_subset_subdifferentiabilityDomain_of_convexOn
    (hconv : ConvexOn f (effectiveDomain f))
    :
    ri (effectiveDomain f) ⊆ {x : H | SubdifferentiableAt f x} := by
  intro x hx
  let V : Submodule ℝ H := (_root_.affineSpan ℝ (effectiveDomain f)).direction
  let T : Set V := ((↑) : V → H) ⁻¹' (effectiveDomain f - ({x} : Set H))
  let φ : V →ᵃ[ℝ] H :=
    { toFun := fun v ↦ (v : H) + x
      linear := V.subtype
      map_vadd' := by
        intro p v
        change (((v + p : V) : H) + x) = (v : H) + (((p : V) : H) + x)
        simp [add_assoc] }
  let fV : V → Set.Ioi (⊥ : EReal) := fun v ↦ f (φ v)
  have hx_dom : x ∈ effectiveDomain f := (Set.mem_relativeInterior_iff.mp hx).1
  have hx_intrinsic : x ∈ intrinsicInterior ℝ (effectiveDomain f) := by
    rw [← relativeInterior_eq_intrinsicInterior_of_finiteDimensional
      (ConvexOn.convex_effectiveDomain hconv)]
    exact hx
  have hzero_int_T : (0 : V) ∈ interior T := by
    simpa [V, T] using
      (intrinsicInterior_mem_iff_zero_mem_interior_translated_direction_preimage
        (C := effectiveDomain f) hx_dom).mp hx_intrinsic
  have hset : φ ⁻¹' effectiveDomain f = T := by
    ext v
    simp only [T, φ, Set.mem_preimage, AffineMap.coe_mk, Set.mem_sub, Set.mem_singleton_iff]
    constructor
    · intro hv
      exact ⟨(v : H) + x, hv, x, rfl, by abel⟩
    · rintro ⟨y, hy, _, rfl, h⟩
      rw [← h, sub_add_cancel]
      exact hy
  have hzero_int : (0 : V) ∈ interior (effectiveDomain fV) := by
    change (0 : V) ∈ interior (φ ⁻¹' effectiveDomain f)
    rw [hset]
    exact hzero_int_T
  have hconvV : ConvexOn fV (effectiveDomain fV) := by
    refine ⟨⟨0, interior_subset hzero_int⟩, subset_rfl, ?_⟩
    intro v₁ hv₁ v₂ hv₂ a ha0 ha1
    have hpt : φ (a • v₁ + (1 - a) • v₂) = a • φ v₁ + (1 - a) • φ v₂ := by
      change ((a • v₁ + (1 - a) • v₂ : V) : H) + x =
        a • ((v₁ : H) + x) + (1 - a) • ((v₂ : H) + x)
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
      module
    change (f (φ (a • v₁ + (1 - a) • v₂)) : EReal) ≤ _
    rw [hpt]
    exact hconv.2.2 hv₁ hv₂ ha0 ha1
  have hcontIn : ContinuousAtInEffectiveDomain fV 0 := by
    rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hzero_int) with ⟨ρ, hρ, hball⟩
    have hconvV_real : _root_.ConvexOn ℝ (effectiveDomain fV) (fun v : V ↦ (fV v : EReal).toReal) :=
      ConvexOn.toReal_convexOn_effectiveDomain hconvV
    have hcontWithin := (_root_.ConvexOn.continuousOn_interior hconvV_real) 0 hzero_int
    exact ⟨ρ, hρ, hball.trans interior_subset,
      hcontWithin.continuousAt (isOpen_interior.mem_nhds hzero_int)⟩
  rcases (subdifferential_nonempty_and_weaklyCompact_of_continuousAtOnEffectiveDomain
      fV hconvV hcontIn).1 with ⟨uV, huV⟩
  change SubdifferentiableAt f x
  rw [subdifferentiableAt_iff_mem_dom, SetValuedOperator.mem_dom_iff]
  refine ⟨(uV : H), ?_⟩
  rw [mem_subdifferential_iff] at huV ⊢
  intro y
  by_cases hy : y ∈ effectiveDomain f
  · have hyV : y - x ∈ V := by
      change y - x ∈ (_root_.affineSpan ℝ (effectiveDomain f)).direction
      rw [direction_affineSpan]
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy hx_dom
    let v : V := ⟨y - x, hyV⟩
    have hv_spec := huV v
    have hφv : φ v = y := by
      change (y - x) + x = y
      abel
    have hφ0 : φ 0 = x := by
      change (0 : H) + x = x
      simp
    have hinner : ⟪v - 0, uV⟫_ℝ = ⟪y - x, (uV : H)⟫_ℝ := by
      rw [sub_zero]
      rfl
    change (⟪v - 0, uV⟫_ℝ : EReal) + (f (φ 0) : EReal) ≤ (f (φ v) : EReal) at hv_spec
    rw [hinner, hφ0, hφv] at hv_spec
    exact hv_spec
  · have hy_top : (f y : EReal) = ⊤ :=
      le_antisymm le_top (not_lt.mp (by simpa [mem_effectiveDomain_iff] using hy))
    change (⟪y - x, (uV : H)⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal)
    rw [hy_top]
    exact le_top

-- Proof sketch: by clause (i), choose `x ∈ ri (effectiveDomain f)` together with a subgradient
-- `u ∈ ∂ f x`. The defining subgradient inequality then exhibits the affine map
-- `y ↦ ⟪y, u⟫ + ((f x : EReal).toReal - ⟪x, u⟫)` as a continuous affine minorant of `f`.
/-- Corollary 16.18 (3): clause (ii). An `]-∞,+∞]`-valued function convex on its effective domain
on a finite-dimensional real Hilbert space admits a continuous affine minorant. -/
theorem exists_continuousAffineMinorantWithSlope_of_convexOn
    (hconv : ConvexOn f (effectiveDomain f))
    :
    ∃ u : H, HasContinuousAffineMinorantWithSlope f.asEReal u := by
  rcases relativeInterior_effectiveDomain_nonempty_of_convexOn f hconv with ⟨x, hx_ri⟩
  have hx_sub :
      SubdifferentiableAt f x :=
    relativeInterior_effectiveDomain_subset_subdifferentiabilityDomain_of_convexOn f hconv hx_ri
  rw [subdifferentiableAt_iff_mem_dom, SetValuedOperator.mem_dom_iff] at hx_sub
  rcases hx_sub with ⟨u, hu⟩
  -- Use the chosen subgradient to build the affine minorant with slope `u`.
  exact ⟨u, hasContinuousAffineMinorantWithSlope_of_mem_subdifferential f hconv hu⟩

end SubdifferentialContinuity

end ERealFunction
