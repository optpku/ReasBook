/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Definition_2_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_7
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Definition_17_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_48

open InnerProductSpace
open scoped InnerProductSpace Pointwise

universe u v

namespace ERealFunction

section DifferentiabilityOfConvexFunctions

variable {I : Type v} [Finite I]
variable {H : I → Type u}
variable [∀ i, NormedAddCommGroup (H i)]

variable [∀ i, InnerProductSpace ℝ (H i)]

attribute [local instance] Classical.decEq

omit [∀ i, InnerProductSpace ℝ (H i)] in
/-- Helper for Proposition 17 34: reinserting the original active coordinate into a slice recovers
the base point. -/
private theorem coordinateSlice_eq_base (x : lp H 2) (i : I) :
    coordinateSlice x i (x i) = x := by
  -- Compare the slice and the base point coordinatewise.
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [coordinateSlice_apply_of_ne, hj]

/-- Helper for Proposition 17 34: coordinate slices preserve convex combinations in the active
coordinate. -/
private theorem coordinateSlice_convexCombination
    (x : lp H 2) (i : I) (y z : H i) (α : ℝ) :
    α • coordinateSlice x i y + (1 - α) • coordinateSlice x i z =
      coordinateSlice x i (α • y + (1 - α) • z) := by
  -- Only the distinguished coordinate changes, so extensionality reduces the identity to two
  -- coordinate computations.
  ext j
  by_cases hj : j = i
  · subst hj
    change (α • Function.update x j y + (1 - α) • Function.update x j z) j =
      Function.update x j (α • y + (1 - α) • z) j
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    simp
  · change (α • Function.update x i y + (1 - α) • Function.update x i z) j =
      Function.update x i (α • y + (1 - α) • z) j
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    simp [Function.update, hj]

/-- Helper for Proposition 17 34: precomposing a convex function with a coordinate slice preserves
convexity on the effective domain of that slice. -/
lemma convexOn_coordinateSlice
    {f : lp H 2 → Set.Ioi (⊥ : EReal)} (hconv : ConvexOn f (effectiveDomain f))
    {x : lp H 2} (hx : x ∈ effectiveDomain f) (i : I) :
    ConvexOn (f ∘ coordinateSlice x i) (effectiveDomain (f ∘ coordinateSlice x i)) := by
  have hxslice : x i ∈ effectiveDomain (f ∘ coordinateSlice x i) := by
    -- The slice through `x` at its own active coordinate is exactly `x`.
    simpa [effectiveDomain, Function.comp_apply, coordinateSlice_eq_base] using hx
  refine ⟨⟨x i, hxslice⟩, ?_, ?_⟩
  · -- The chosen set is already the effective domain of the sliced function.
    intro y hy
    exact hy
  · intro y hy z hz α hα0 hα1
    have hy' : coordinateSlice x i y ∈ effectiveDomain f := by
      exact hy
    have hz' : coordinateSlice x i z ∈ effectiveDomain f := by
      exact hz
    -- Apply convexity to the two slice points and rewrite the resulting convex combination.
    simpa [Function.comp_apply, coordinateSlice_convexCombination] using
      hconv.ineq hy' hz' hα0 hα1

/-- Helper for Proposition 17 34: moving the active coordinate of a slice moves the point of the
Hilbert sum along the corresponding coordinate vector. -/
private theorem coordinateSlice_add_smul (x : lp H 2) (i : I) (t : ℝ) (y : H i) :
    coordinateSlice x i (x i + t • y) = x + t • lp.single 2 i y := by
  ext j
  rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]
  by_cases hj : j = i
  · subst hj
    rw [coordinateSlice_apply_self, lp.single_apply_self]
  · rw [coordinateSlice_apply_of_ne _ hj _, lp.single_apply_ne _ _ _ hj, smul_zero, add_zero]

/-- Helper for Proposition 17 34: if `x` lies in the core of the effective domain, then so does its
active coordinate for every coordinate slice through `x`. -/
private theorem apply_mem_core_effectiveDomain_coordinateSlice
    {f : lp H 2 → Set.Ioi (⊥ : EReal)} (hconv : ConvexOn f (effectiveDomain f))
    {x : lp H 2} (hxcore : x ∈ Set.core (effectiveDomain f)) (i : I) :
    x i ∈ Set.core (effectiveDomain (f ∘ coordinateSlice x i)) := by
  obtain ⟨hx, hcone⟩ := Set.mem_core_iff.1 hxcore
  have hxi : x i ∈ effectiveDomain (f ∘ coordinateSlice x i) := by
    change coordinateSlice x i (x i) ∈ effectiveDomain f
    rwa [coordinateSlice_eq_base]
  refine Set.mem_core_iff.2 ⟨hxi, Set.eq_univ_of_forall fun y ↦ ?_⟩
  have hy : lp.single 2 i y ∈ ConvexCone.hull ℝ (effectiveDomain f - {x}) := by
    rw [← SetLike.mem_coe, ← Set.cone_def, hcone]
    exact Set.mem_univ _
  -- Write the coordinate vector as `r • (c - x)`; then the step `r⁻¹ • y` stays in the domain.
  obtain ⟨r, hr, _, ⟨c, hc, x', hx', rfl⟩, hrc⟩ :=
    (ConvexCone.mem_hull_of_convex (hconv.convex_effectiveDomain.sub (convex_singleton x))).1 hy
  have hstep : coordinateSlice x i (x i + r⁻¹ • y) = c := by
    rw [coordinateSlice_add_smul, ← hrc, Set.mem_singleton_iff.1 hx', inv_smul_smul₀ hr.ne',
      add_sub_cancel]
  have hmem : r⁻¹ • y ∈
      ConvexCone.hull ℝ (effectiveDomain (f ∘ coordinateSlice x i) - {x i}) := by
    refine ConvexCone.subset_hull ⟨x i + r⁻¹ • y, ?_, x i, rfl, add_sub_cancel_left _ _⟩
    change coordinateSlice x i (x i + r⁻¹ • y) ∈ effectiveDomain f
    rwa [hstep]
  exact (ConvexCone.smul_mem_iff _ (inv_pos.2 hr)).1 hmem

/-- Helper for Proposition 17 34: every ambient subgradient at a point `x` in the core of the
effective domain agrees coordinatewise with the assembled slice gradients. The core condition is
needed because `EReal.toReal` sends `⊤` to `0`: for the indicator of `[0, ∞)` at `0`, the real
representative has derivative `0`, but `-1` is also a subgradient. -/
lemma subgradient_coordinate_eq_gradient
    {f : lp H 2 → Set.Ioi (⊥ : EReal)} (hconv : ConvexOn f (effectiveDomain f))
    {x : lp H 2} (hxsub : SubdifferentiableAt f x)
    (hxcore : x ∈ Set.core (effectiveDomain f)) (grad : lp H 2)
    (hgrad : ∀ i,
      HasGateauxDerivativeAt
        (fun y ↦ (f (coordinateSlice x i y) : EReal).toReal)
        (toDualMap ℝ (H i) (grad i)) (x i))
    {u : lp H 2} (hu : u ∈ (∂ f) x) (i : I) :
    u i = grad i := by
  -- The coordinate `u i` is a subgradient of the slice, whose subdifferential is a singleton.
  have hui := subdifferential_subset_coordinatewise_subdifferential hu i
  rw [subdifferential_eq_singleton_of_hasGateauxDerivativeAt (f ∘ coordinateSlice x i)
    (convexOn_coordinateSlice hconv (hxsub.mem_effectiveDomain hconv.nonempty) i)
    (apply_mem_core_effectiveDomain_coordinateSlice hconv hxcore i) (grad i) (hgrad i)] at hui
  exact Set.mem_singleton_iff.1 hui

-- Proof sketch: Proposition 16.7 sends every `u ∈ ∂ f(x)` to a family of slice subgradients.
-- Since `hconv.nonempty` and `SubdifferentiableAt f x` imply `x ∈ effectiveDomain f`, Proposition
-- 17.31 (1) makes each slice subdifferential the singleton `{grad i}` and identifies `x i` with
-- an effective-domain point of the `i`-th slice. Thus every subgradient of `f` at `x` must agree
-- coordinatewise with `grad`, hence equal `grad` itself in `lp H 2`; `SubdifferentiableAt f x`
-- supplies the nonemptiness needed to conclude equality with that singleton.
/-- At a subdifferentiability point `x` in the core of the effective domain, if every coordinate
slice through `x` has Gâteaux gradient `grad i`, then the subdifferential of `f` at `x` is the
singleton consisting of the assembled coordinatewise gradient. As in Proposition 17.31 (1), the
core condition is needed because `EReal.toReal` sends `⊤` to `0`. -/
theorem subdifferential_eq_singleton_of_coordinatewise_hasGateauxDerivativeAt
    {f : lp H 2 → Set.Ioi (⊥ : EReal)} (hconv : ConvexOn f (effectiveDomain f))
    {x : lp H 2} (hxsub : SubdifferentiableAt f x)
    (hxcore : x ∈ Set.core (effectiveDomain f)) (grad : lp H 2)
    (hgrad : ∀ i,
      HasGateauxDerivativeAt
        (fun y ↦ (f (coordinateSlice x i y) : EReal).toReal)
        (toDualMap ℝ (H i) (grad i)) (x i)) :
    (∂ f) x = ({grad} : Set (lp H 2)) := by
  have hall : ∀ u ∈ (∂ f) x, u = grad := fun u hu ↦
    lp.ext (funext fun i ↦ subgradient_coordinate_eq_gradient hconv hxsub hxcore grad hgrad hu i)
  obtain ⟨u, hu⟩ : ((∂ f) x).Nonempty := hxsub
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, hall⟩
  rwa [← hall u hu]

variable [∀ i, CompleteSpace (H i)]

omit [Finite I] in
/-- Helper for Proposition 17 34: source continuity in the effective domain yields a nonempty
subdifferential, hence subdifferentiability. -/
lemma subdifferentiableAt_of_continuousAtInEffectiveDomain
    {f : lp H 2 → Set.Ioi (⊥ : EReal)} (hconv : ConvexOn f (effectiveDomain f))
    {x : lp H 2} (hxcont : ContinuousAtInEffectiveDomain f x) :
    SubdifferentiableAt f x := by
  -- Proposition 16.17(2) gives a nonempty subdifferential, which is exactly subdifferentiability.
  rw [subdifferentiableAt_iff_mem_dom, SetValuedOperator.mem_dom_iff]
  exact
    (subdifferential_nonempty_and_weaklyCompact_of_continuousPoint
      f hconv hxcont).1

/-- Companion bridge for Proposition 17.34: if the slice Gâteaux derivatives are represented by
the coordinates of `grad`, then the finite-valued representative of `f` has Gâteaux derivative
`toDualMap ℝ (lp H 2) grad` at `x`, encoding the assembled gradient formula `(17.46)`. -/
theorem hasGateauxDerivativeAt_of_coordinatewise_hasGateauxDerivativeAt
    {f : lp H 2 → Set.Ioi (⊥ : EReal)} (hproper : IsProper f.asEReal)
    (hconv : ConvexOn f (effectiveDomain f))
    {x : lp H 2} (hxcont : ContinuousAtInEffectiveDomain f x)
    (grad : lp H 2)
    (hgrad : ∀ i,
      HasGateauxDerivativeAt
        (fun y ↦ (f (coordinateSlice x i y) : EReal).toReal)
        (toDualMap ℝ (H i) (grad i)) (x i)) :
    HasGateauxDerivativeAt
      (fun z ↦ (f z : EReal).toReal)
      (toDualMap ℝ (lp H 2) grad) x := by
  obtain ⟨ρ, hρ, hball, -⟩ := id hxcont
  have hxcore : x ∈ Set.core (effectiveDomain f) :=
    mem_core_effectiveDomain_of_mem_interior f
      (mem_interior.2 ⟨Metric.ball x ρ, hball, Metric.isOpen_ball, Metric.mem_ball_self hρ⟩)
  -- The subdifferential is the singleton `{grad}`, so Proposition 17.31 (2) applies.
  exact hasGateauxDerivativeAt_of_subdifferential_eq_singleton_of_continuousAtOnEffectiveDomain
    f hconv hxcont (subdifferential_eq_singleton_of_coordinatewise_hasGateauxDerivativeAt hconv
      (subdifferentiableAt_of_continuousAtInEffectiveDomain hconv hxcont) hxcore grad hgrad)

/-- Companion for Proposition 17.34: under the source hypotheses there is an assembled
`grad : lp H 2` whose `i`-th coordinate is the Gâteaux gradient of
`f ∘ coordinateSlice x i` at `x i`; equivalently, `(17.46)` holds and `toDualMap ℝ (lp H 2) grad`
is the Gâteaux derivative of the finite-valued representative of `f` at `x`. -/
theorem exists_lpGradient_of_coordinatewise_gateauxDifferentiableAt
    {f : lp H 2 → Set.Ioi (⊥ : EReal)} (hproper : IsProper f.asEReal)
    (hconv : ConvexOn f (effectiveDomain f))
    {x : lp H 2} (hxcont : ContinuousAtInEffectiveDomain f x)
    (hslice : ∀ i, ∃ A : H i →L[ℝ] ℝ,
      ∀ y : H i, HasDirectionalDerivativeAt (f ∘ coordinateSlice x i) (x i) y (A y : EReal)) :
    ∃ grad : lp H 2,
      HasGateauxDerivativeAt
        (fun z ↦ (f z : EReal).toReal)
        (toDualMap ℝ (lp H 2) grad) x ∧
      ∀ i,
        HasGateauxDerivativeAt
          (fun y ↦ (f (coordinateSlice x i y) : EReal).toReal)
          (toDualMap ℝ (H i) (grad i)) (x i) := by
  choose A hA using hslice
  -- Assemble the Riesz vectors of the slice derivatives.
  let grad : lp H 2 := ⟨fun i ↦ (toDual ℝ (H i)).symm (A i), Memℓp.all _⟩
  have hgrad : ∀ i, HasGateauxDerivativeAt
      (fun y ↦ (f (coordinateSlice x i y) : EReal).toReal)
      (toDualMap ℝ (H i) (grad i)) (x i) := fun i ↦ by
    have hi : toDualMap ℝ (H i) (grad i) = A i := (toDual ℝ (H i)).apply_symm_apply (A i)
    rw [hi]
    exact hasGateauxDerivativeAt_toReal_of_forall_hasDirectionalDerivativeAt (hA i)
  exact ⟨grad, hasGateauxDerivativeAt_of_coordinatewise_hasGateauxDerivativeAt hproper hconv hxcont
    grad hgrad, hgrad⟩

-- Proof sketch: continuity on the effective domain gives subdifferentiability at `x`. The slice
-- hypotheses already use the Chapter 17 owner `GateauxDifferentiableAt`, so each coordinate slice
-- carries a source Gâteaux derivative map. Passing to the corresponding coordinatewise real
-- Gâteaux gradients yields a candidate assembled gradient `grad`; the previous theorem identifies
-- `∂ f(x)` with `{grad}`, and the Chapter 17 directional-derivative characterization then gives
-- the global source-facing witness at `x`.
/-- Proposition 17.34: for a proper convex function on a finite Hilbert sum, if `x` is a
continuity point on the effective domain and every coordinate slice `f ∘ coordinateSlice x i` is
Gâteaux differentiable at `x i`, then `f` is Gâteaux differentiable at `x` in the Chapter 17
source sense. The assembled gradient formula `(17.46)` is recorded by the companion theorem
above. -/
theorem gateauxDifferentiableAt_of_coordinatewise_gateauxDifferentiableAt
    {f : lp H 2 → Set.Ioi (⊥ : EReal)} (hproper : IsProper f.asEReal)
    (hconv : ConvexOn f (effectiveDomain f))
    {x : lp H 2} (hxcont : ContinuousAtInEffectiveDomain f x)
    (hslice : ∀ i, ∃ A : H i →L[ℝ] ℝ,
      ∀ y : H i, HasDirectionalDerivativeAt (f ∘ coordinateSlice x i) (x i) y (A y : EReal)) :
    ∃ A : lp H 2 →L[ℝ] ℝ,
      ∀ y : lp H 2, HasDirectionalDerivativeAt f x y (A y : EReal) := by
  obtain ⟨grad, hgrad, -⟩ :=
    exists_lpGradient_of_coordinatewise_gateauxDifferentiableAt hproper hconv hxcont hslice
  obtain ⟨ρ, hρ, hball, -⟩ := hxcont
  -- On a ball inside the effective domain, the real derivative is the source derivative.
  exact GateauxDifferentiableAt.of_toRealWithin_subset_effectiveDomain (Metric.mem_ball_self hρ)
    hball ⟨toDualMap ℝ (lp H 2) grad,
      HasRadialSegmentsAt.of_mem_nhds (Metric.ball_mem_nhds x hρ), hgrad.2⟩

end DifferentiabilityOfConvexFunctions

end ERealFunction
