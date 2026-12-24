/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Definition_2_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Fact_6_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_14

universe u

namespace ERealFunction

open InnerProductSpace
open scoped Pointwise Set

section DifferentiabilityAndContinuity

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Gâteaux differentiability for an extended-real-valued function at `x`: a continuous linear map
realizes all directional derivatives from Definition 17.1. -/
def GateauxDifferentiableAt (f : H → Set.Ioi (⊥ : EReal)) (x : H) : Prop :=
  ∃ A : H →L[ℝ] ℝ, ∀ y : H, HasDirectionalDerivativeAt f x y (A y : EReal)

/-- On the effective domain, the extended-real difference quotient agrees with the real quotient
obtained from `EReal.toReal`. -/
private theorem quotient_eq_coe_toReal_of_mem_effectiveDomain
    (f : H → Set.Ioi (⊥ : EReal)) {x y : H} (hx : x ∈ effectiveDomain f)
    {α : ℝ} (hα : 0 < α) (hαdom : x + α • y ∈ effectiveDomain f) :
    ((f (x + α • y) : EReal) - (f x : EReal)) / α =
      ((((f (x + α • y) : EReal).toReal - (f x : EReal).toReal) / α : ℝ) : EReal) := by
  have _ : α ≠ 0 := hα.ne'
  rw [EReal.coe_div, EReal.coe_sub,
    EReal.coe_toReal (mem_effectiveDomain_iff.1 hαdom).ne (f (x + α • y)).2.ne',
    EReal.coe_toReal (mem_effectiveDomain_iff.1 hx).ne (f x).2.ne']

/-- Helper for Proposition 17.48: along a direction with a finite directional derivative, short
steps stay in the effective domain. -/
private theorem eventually_add_smul_mem_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} {x y : H} {r : ℝ}
    (h : HasDirectionalDerivativeAt f x y (r : EReal)) :
    ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + α • y ∈ effectiveDomain f := by
  obtain ⟨hx, hlim⟩ := h
  filter_upwards [hlim.eventually_lt_const (EReal.coe_lt_top r), self_mem_nhdsWithin] with α hlt hα
  rw [mem_effectiveDomain_iff]
  by_contra hnot
  -- Outside the effective domain the difference quotient is `⊤`.
  rw [not_lt, top_le_iff] at hnot
  rw [hnot, EReal.top_sub (mem_effectiveDomain_iff.1 hx).ne,
    EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hα) (EReal.coe_ne_top α)] at hlt
  exact lt_irrefl _ hlt

/-- Gâteaux differentiability already places `x` in the effective domain because each directional
derivative in Definition 17.1 is only defined there. -/
theorem GateauxDifferentiableAt.mem_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} {x : H}
    (hdiff : GateauxDifferentiableAt f x) :
    x ∈ effectiveDomain f := by
  obtain ⟨A, hA⟩ := hdiff
  exact (hA 0).1

/-- If a continuous linear map `A` realizes all directional derivatives of `f` at `x`, then `A` is
the Gâteaux derivative at `x` of the finite real representative of `f`. -/
theorem hasGateauxDerivativeAt_toReal_of_forall_hasDirectionalDerivativeAt
    {f : H → Set.Ioi (⊥ : EReal)} {x : H} {A : H →L[ℝ] ℝ}
    (hA : ∀ y : H, HasDirectionalDerivativeAt f x y (A y : EReal)) :
    HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) A x := by
  refine hasGateauxDerivativeAt_iff_tendsto_directionalDifferenceQuotient.2 fun y ↦ ?_
  have hreal : Filter.Tendsto
      (fun α : ℝ ↦ ((f (x + α • y) : EReal).toReal - (f x : EReal).toReal) / α)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) := by
    refine EReal.tendsto_coe.1 ((hA y).2.congr' ?_)
    filter_upwards [eventually_add_smul_mem_effectiveDomain (hA y), self_mem_nhdsWithin]
      with α hαdom hα
    exact quotient_eq_coe_toReal_of_mem_effectiveDomain f (hA y).1 hα hαdom
  refine hreal.congr fun α ↦ ?_
  rw [smul_eq_mul, one_div, inv_mul_eq_div]

/-- Extended-real Gâteaux differentiability yields the Chapter 2 canonical
`_root_.GateauxDifferentiableAt` owner for the finite real representative of `f`. -/
theorem GateauxDifferentiableAt.toReal
    {f : H → Set.Ioi (⊥ : EReal)} {x : H}
    (hdiff : GateauxDifferentiableAt f x) :
    _root_.GateauxDifferentiableAt (fun z ↦ (f z : EReal).toReal) x := by
  obtain ⟨A, hA⟩ := hdiff
  exact ⟨A, hasGateauxDerivativeAt_toReal_of_forall_hasDirectionalDerivativeAt hA⟩

/-- A Gâteaux derivative of the real-valued representative on a subset of the effective domain
induces the corresponding source directional derivatives. -/
private theorem hasDirectionalDerivativeAt_of_hasGateauxDerivativeWithinAt_subset_effectiveDomain
    (f : H → Set.Ioi (⊥ : EReal)) {U : Set H} {x : H} (hxU : x ∈ U)
    (hU_dom : U ⊆ effectiveDomain f) {A : H →L[ℝ] ℝ}
    (hA : HasGateauxDerivativeWithinAt (fun z ↦ (f z : EReal).toReal) A U x) (y : H) :
    HasDirectionalDerivativeAt f x y (A y : EReal) := by
  have hx : x ∈ effectiveDomain f := hU_dom hxU
  obtain ⟨β, hβ, hsegment⟩ := hA.hasRadialSegmentsAt y
  have hreal : Filter.Tendsto
      (fun α : ℝ ↦ ((f (x + α • y) : EReal).toReal - (f x : EReal).toReal) / α)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) := by
    refine (hA.tendsto_directionalDifferenceQuotient y).congr fun α ↦ ?_
    rw [smul_eq_mul, one_div, inv_mul_eq_div]
  -- On a short segment inside `U`, the extended-real quotient is the real one.
  refine ⟨hx, (EReal.tendsto_coe.2 hreal).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hβ] with α hα
  exact (quotient_eq_coe_toReal_of_mem_effectiveDomain f hx hα.1
    (hU_dom (hsegment α ⟨hα.1.le, hα.2.le⟩))).symm

namespace GateauxDifferentiableAt

/-- On a subset of the effective domain, Gâteaux differentiability of the finite real
representative within that subset implies the Chapter 17 source notion of Gâteaux
differentiability. -/
theorem of_toRealWithin_subset_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} {U : Set H} {x : H} (hxU : x ∈ U)
    (hU_dom : U ⊆ effectiveDomain f)
    (hgateaux : GateauxDifferentiableWithinAt (fun z ↦ (f z : EReal).toReal) U x) :
    GateauxDifferentiableAt f x := by
  obtain ⟨A, hA⟩ := hgateaux
  exact ⟨A, hasDirectionalDerivativeAt_of_hasGateauxDerivativeWithinAt_subset_effectiveDomain f
    hxU hU_dom hA⟩

end GateauxDifferentiableAt

-- Proof sketch: source Gâteaux differentiability gives a finite directional derivative in every
-- direction. Proposition 17.2 identifies those values with the canonical directional derivative,
-- so every direction lies in `dom (directionalDerivative f x)`. Proposition 17.2 (8) then yields
-- `cone (effectiveDomain f - {x}) = univ`, which is exactly `x ∈ core (effectiveDomain f)`.
/-- Source Gâteaux differentiability of a convex `]-∞,+∞]`-valued function forces the base point to
lie in the algebraic core of its effective domain. -/
theorem mem_core_effectiveDomain_of_convexOn_of_gateauxDifferentiableAt
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f))
    {x : H} (hdiff : GateauxDifferentiableAt f x) :
    x ∈ Set.core (effectiveDomain f) := by
  have hx := hdiff.mem_effectiveDomain
  obtain ⟨A, hA⟩ := hdiff
  refine Set.mem_core_iff.2 ⟨hx, Set.eq_univ_of_forall fun y ↦ ?_⟩
  rw [← dom_directionalDerivative_eq_cone_effectiveDomain_sub_singleton (f := f) hconv hx]
  change directionalDerivative f x y < ⊤
  rw [directionalDerivative_eq_of_hasDirectionalDerivativeAt f hconv (hA y)]
  exact EReal.coe_lt_top _

end DifferentiabilityAndContinuity

section LowerSemicontinuity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H]

-- Proof sketch: represent the chosen source derivative map by its Riesz vector `gradf`. For each
-- direction `y`, Proposition 17.2 rewrites the source derivative value as `f′(x; y)`, so
-- Proposition 17.14 identifies `gradf` as a subgradient at `x`. Proposition 16.4 (5) then yields
-- lower semicontinuity at `x`.
/-- Proposition 17.48 (1): clause (i). If a convex `]-∞,+∞]`-valued function is Gâteaux
differentiable at an effective-domain point `x` in the source Chapter 17 sense, then it is lower
semicontinuous at `x`. -/
theorem lowerSemicontinuousAt_of_convexOn_of_gateauxDifferentiableAt
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f))
    {x : H} (hdiff : GateauxDifferentiableAt f x) :
    LowerSemicontinuousAt f.asEReal x := by
  have hx := hdiff.mem_effectiveDomain
  obtain ⟨A, hA⟩ := hdiff
  -- The Riesz vector of the derivative is a subgradient.
  have hsub : (toDual ℝ H).symm A ∈ (∂ f) x := by
    refine (mem_subdifferential_iff_inner_le_directionalDerivative f hconv hx).2 fun y ↦ ?_
    rw [directionalDerivative_eq_of_hasDirectionalDerivativeAt f hconv (hA y), real_inner_comm,
      toDual_symm_apply]
  exact SubdifferentiableAt.lowerSemicontinuousAt ⟨_, hsub⟩

end LowerSemicontinuity

section FiniteDimensional

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

-- Proof sketch: source Gâteaux differentiability gives a finite directional derivative in every
-- direction. Proposition 17.2 identifies those values with the canonical directional derivative,
-- so every direction lies in `dom (directionalDerivative f x)`. Proposition 17.2 (8) then yields
-- `cone (effectiveDomain f - {x}) = univ`, i.e. `x ∈ core (effectiveDomain f)`. In finite
-- dimension this cone equality forces the affine span of `effectiveDomain f` to be all of `H`,
-- hence `interior (effectiveDomain f)` is nonempty; the convex-set core/interior bridge then
-- upgrades core membership to interior membership.
/-- Proposition 17.48 (2): clause (ii). In finite dimension, a Gâteaux differentiability point of
a convex `]-∞,+∞]`-valued function lies in the interior of its effective domain. The
differentiability hypothesis is again the source Chapter 17 notion. -/
theorem mem_interior_effectiveDomain_of_convexOn_of_gateauxDifferentiableAt
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f))
    {x : H} (hdiff : GateauxDifferentiableAt f x) :
    x ∈ interior (effectiveDomain f) := by
  have hconvex : Convex ℝ (effectiveDomain f) := hconv.convex_effectiveDomain
  obtain ⟨hx, hcone⟩ := Set.mem_core_iff.1
    (mem_core_effectiveDomain_of_convexOn_of_gateauxDifferentiableAt f hconv hdiff)
  -- Every direction is a positive multiple of a difference `c - x` with `c` in the domain.
  have hdirection : ∀ y : H, ∃ r : ℝ, 0 < r ∧ ∃ c ∈ effectiveDomain f, r • (c - x) = y := by
    intro y
    have hy : y ∈ ConvexCone.hull ℝ (effectiveDomain f - {x}) := by
      rw [← SetLike.mem_coe, ← Set.cone_def, hcone]
      exact Set.mem_univ y
    obtain ⟨r, hr, _, ⟨c, hc, x', hx', rfl⟩, hrc⟩ :=
      (ConvexCone.mem_hull_of_convex (hconvex.sub (convex_singleton x))).1 hy
    exact ⟨r, hr, c, hc, by rw [← hrc, Set.mem_singleton_iff.1 hx']⟩
  -- Hence the domain spans the space, so it has nonempty interior in finite dimension.
  have hspan : affineSpan ℝ (effectiveDomain f) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ H H ⟨x, hx⟩,
      eq_top_iff]
    intro y _
    obtain ⟨r, -, c, hc, rfl⟩ := hdirection y
    exact (vectorSpan ℝ (effectiveDomain f)).smul_mem r (vsub_mem_vectorSpan ℝ hc hx)
  obtain ⟨z, hz⟩ := hconvex.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  -- The point `x` lies strictly between the interior point `z` and a point of the domain.
  obtain ⟨r, hr, c, hc, hrc⟩ := hdirection (x - z)
  refine hconvex.openSegment_interior_self_subset_interior hz hc
    ⟨(1 + r)⁻¹, (1 + r)⁻¹ * r, by positivity, by positivity, ?_, ?_⟩
  · have h1 : 1 + r ≠ 0 := by positivity
    field_simp
  · have hx' : (1 + r) • x = z + r • c := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add] at hrc
      rw [add_smul, one_smul, add_comm z, hrc]
    rw [mul_smul, ← smul_add, ← hx', inv_smul_smul₀ (by positivity)]

-- Proof sketch: clause (iii) is exactly the canonical finite-dimensional continuity theorem for
-- the finite representative of a convex function on the interior of its effective domain.
/- Proposition 17.48 (3): in finite dimension, the finite-valued representative of a convex
`]-∞,+∞]`-valued function is continuous on the interior of its effective domain. This is exactly
`_root_.ConvexOn.continuousOn_interior` applied to `hconv.toReal_convexOn_effectiveDomain`. -/
#check _root_.ConvexOn.continuousOn_interior

end FiniteDimensional

end ERealFunction
