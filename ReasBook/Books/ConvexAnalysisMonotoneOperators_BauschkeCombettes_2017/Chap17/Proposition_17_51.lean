/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_48

universe u

namespace ERealFunction

section DifferentiabilityAndContinuity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Proof sketch: choose `x ∈ U`; Proposition 17.48 gives lower semicontinuity of `f` at `x`. On a
-- small ball `C ⊆ U`, the localized function `g = f + ι_C` belongs to `Γ₀(H)`, so Corollary 8.39
-- gives continuity of the finite representative on `interior C`; hence `f` is continuous at `x`.
-- Theorem 8.38 then propagates this local continuity to all of `interior (effectiveDomain f)`.
/-
Bridge/view: Gâteaux differentiability of the finite real representative on `U` yields the
Chapter 17 source differentiability owner at each point of `U`.
-/
omit [CompleteSpace H] in
theorem gateauxDifferentiableAtOn_of_toReal_gateauxDifferentiableOn
    (f : H → Set.Ioi (⊥ : EReal)) {U : Set H} (hU_dom : U ⊆ effectiveDomain f)
    (hgateaux : GateauxDifferentiableOn (fun x ↦ (f x : EReal).toReal) U) :
    U ⊆ {x : H | GateauxDifferentiableAt f x} := by
  intro x hx
  exact GateauxDifferentiableAt.of_toRealWithin_subset_effectiveDomain hx hU_dom (hgateaux x hx)

open Classical in
/-- Helper for Proposition 17.51: the function that agrees with `f` on `C` and is `⊤` elsewhere. -/
private noncomputable def localized (f : H → Set.Ioi (⊥ : EReal)) (C : Set H) :
    H → Set.Ioi (⊥ : EReal) :=
  fun z ↦ if z ∈ C then f z else ⟨⊤, Set.mem_Ioi.2 bot_lt_top⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem localized_of_mem (f : H → Set.Ioi (⊥ : EReal)) {C : Set H} {z : H} (hz : z ∈ C) :
    localized f C z = f z :=
  if_pos hz

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem localized_of_not_mem (f : H → Set.Ioi (⊥ : EReal)) {C : Set H} {z : H}
    (hz : z ∉ C) : (localized f C z : EReal) = ⊤ :=
  congrArg Subtype.val (if_neg hz)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem effectiveDomain_localized {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hC : C ⊆ effectiveDomain f) : effectiveDomain (localized f C) = C := by
  ext z
  rw [mem_effectiveDomain_iff]
  by_cases hz : z ∈ C
  · rw [localized_of_mem f hz]
    exact iff_of_true (hC hz) hz
  · rw [localized_of_not_mem f hz]
    exact iff_of_false (lt_irrefl _) hz

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Proposition 17.51: if `f` is lower semicontinuous at every point of a closed set
`C`, then the localized function is lower semicontinuous. -/
private theorem lowerSemicontinuous_localized {f : H → Set.Ioi (⊥ : EReal)} {C : Set H}
    (hC : IsClosed C) (hf : ∀ z ∈ C, LowerSemicontinuousAt f.asEReal z) :
    LowerSemicontinuous fun z ↦ (localized f C z : EReal) := by
  have hle : ∀ z, (f z : EReal) ≤ (localized f C z : EReal) := fun z ↦ by
    by_cases hz : z ∈ C
    · rw [localized_of_mem f hz]
    · rw [localized_of_not_mem f hz]
      exact le_top
  intro z a ha
  by_cases hz : z ∈ C
  · have ha' : a < (localized f C z : EReal) := ha
    rw [localized_of_mem f hz] at ha'
    exact (hf z hz a ha').mono fun w hw ↦ hw.trans_le (hle w)
  · have ha' : a < (localized f C z : EReal) := ha
    rw [localized_of_not_mem f hz] at ha'
    filter_upwards [hC.isOpen_compl.mem_nhds hz] with w hw
    rw [localized_of_not_mem f hw]
    exact ha'

set_option linter.style.longLine false in
/-- Helper for Proposition 17.51: Corollary 8.39 as an implication. A convex function that is
bounded above on some ball or lower semicontinuous is continuous on the interior of its domain. -/
private theorem continuousPoint_of_mem_interior_effectiveDomain {f : H → Set.Ioi (⊥ : EReal)}
    (hconv : ConvexOn f (effectiveDomain f))
    (h : (∃ x : H, ∃ ρ : ℝ, 0 < ρ ∧
        sSup ((fun y : H ↦ (f y : EReal)) '' Metric.ball x ρ) < ⊤) ∨
      LowerSemicontinuous (fun x : H ↦ (f x : EReal)))
    {x : H} (hx : x ∈ interior (effectiveDomain f)) : ContinuousPoint f x := by
  rw [← continuous_points_eq_interior_effectiveDomain_of_convexOn_of_finiteSupBall_or_lowerSemicontinuous_or_finiteDimensional
    f hconv (h.imp_right Or.inl)] at hx
  exact hx

/-- Every point of an open subset on which the Chapter 17 Gâteaux differentiability owner holds is
automatically an effective-domain point and a Chapter 16 source continuity point of `f`. -/
theorem continuousPoint_of_mem_of_convexOn_gateauxDifferentiableOn
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f))
    {U : Set H} (hU_open : IsOpen U) (hgateaux : U ⊆ {x : H | GateauxDifferentiableAt f x})
    {x : H} (hx : x ∈ U) :
    ContinuousPoint f x := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU_open.mem_nhds hx)
  have hdom : Metric.closedBall x ρ ⊆ effectiveDomain f := fun z hz ↦
    (hgateaux (hball hz)).mem_effectiveDomain
  -- The function localized to a small closed ball is convex and lower semicontinuous.
  have hlocal : ConvexOn (localized f (Metric.closedBall x ρ))
      (effectiveDomain (localized f (Metric.closedBall x ρ))) := by
    rw [effectiveDomain_localized hdom]
    refine ⟨⟨x, Metric.mem_closedBall_self hρ.le⟩, (effectiveDomain_localized hdom).ge,
      fun y hy z hz α hα0 hα1 ↦ ?_⟩
    have hyz : α • y + (1 - α) • z ∈ Metric.closedBall x ρ :=
      convex_closedBall x ρ hy hz hα0.le (sub_nonneg.2 hα1.le) (by ring)
    rw [localized_of_mem f hy, localized_of_mem f hz, localized_of_mem f hyz]
    exact hconv.ineq (hdom hy) (hdom hz) hα0 hα1
  have hlsc : LowerSemicontinuous fun z ↦ (localized f (Metric.closedBall x ρ) z : EReal) :=
    lowerSemicontinuous_localized Metric.isClosed_closedBall fun z hz ↦
      lowerSemicontinuousAt_of_convexOn_of_gateauxDifferentiableAt f hconv (hgateaux (hball hz))
  -- Corollary 8.39 gives continuity of the localized function in the open ball.
  have hinterior : x ∈ interior (effectiveDomain (localized f (Metric.closedBall x ρ))) := by
    rw [effectiveDomain_localized hdom]
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hρ)
  obtain ⟨-, -, -, hcont⟩ :=
    continuousPoint_of_mem_interior_effectiveDomain hlocal (Or.inr hlsc) hinterior
  refine ⟨ρ, hρ, Metric.ball_subset_closedBall.trans hdom, hcont.congr ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hρ] with z hz
  rw [localized_of_mem f (Metric.ball_subset_closedBall hz)]

/-- The Chapter 16 continuity-on-effective-domain owner attached to a point of an open
subset on which the Chapter 17 Gâteaux differentiability owner holds pointwise. -/
theorem continuousAtOnEffectiveDomain_of_mem_of_convexOn_gateauxDifferentiableOn
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f))
    {U : Set H} (hU_open : IsOpen U) (hgateaux : U ⊆ {x : H | GateauxDifferentiableAt f x})
    {x : H} (hx : x ∈ U) :
    ContinuousAtOnEffectiveDomain f x := by
  exact
    ContinuousAtOnEffectiveDomain.of_continuousAtInEffectiveDomain
      (continuousPoint_of_mem_of_convexOn_gateauxDifferentiableOn
        f hconv hU_open hgateaux hx)

/-- A nonempty open effective-domain subset on which the finite real representative of `f` is
Gâteaux differentiable in the Chapter 17 sense supplies a Chapter 16 source continuity point of
`f`. -/
theorem exists_continuousPoint_of_convexOn_gateauxDifferentiableOn
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f))
    (U : Set H) (hU_nonempty : U.Nonempty) (hU_open : IsOpen U)
    (hgateaux : U ⊆ {x : H | GateauxDifferentiableAt f x}) :
    ∃ x : H, ContinuousPoint f x := by
  rcases hU_nonempty with ⟨x, hx⟩
  exact
    ⟨x,
      continuousPoint_of_mem_of_convexOn_gateauxDifferentiableOn
        f hconv hU_open hgateaux hx⟩

/-- Proposition 17.51: if a convex `]-∞,+∞]`-valued function is Gâteaux differentiable on a
nonempty open subset `U` of its effective domain, then its finite-valued representative is
continuous on `interior (effectiveDomain f)`. -/
theorem continuousOn_interior_effectiveDomain_of_convexOn_gateauxDifferentiableOn
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f)) (U : Set H)
    (hU_nonempty : U.Nonempty) (hU_open : IsOpen U)
    (hgateaux : U ⊆ {x : H | GateauxDifferentiableAt f x}) :
    ContinuousOn (fun x ↦ (f x : EReal).toReal) (interior (effectiveDomain f)) := by
  obtain ⟨x, hx⟩ := hU_nonempty
  obtain ⟨ρ, hρ, hball, hcont⟩ :=
    continuousPoint_of_mem_of_convexOn_gateauxDifferentiableOn f hconv hU_open hgateaux hx
  -- Theorem 8.38: continuity at one point bounds `f` above on a ball.
  have htfae : (∃ ρ > 0, Metric.ball x ρ ⊆ effectiveDomain f ∧
      ContinuousAt (fun z ↦ (f z : EReal).toReal) x) ↔
        ∃ ρ > 0, sSup ((fun z ↦ (f z : EReal)) '' Metric.ball x ρ) < ⊤ :=
    (convex_tfae_locallyLipschitzNear_continuousAt_boundedBall_finiteSupBall
      f hconv (hball (Metric.mem_ball_self hρ))).out 1 3
  obtain ⟨r, hr, hsup⟩ := htfae.1 ⟨ρ, hρ, hball, hcont⟩
  intro z hz
  obtain ⟨-, -, -, hcontz⟩ :=
    continuousPoint_of_mem_interior_effectiveDomain hconv (Or.inl ⟨x, r, hr, hsup⟩) hz
  exact hcontz.continuousWithinAt

/-- Companion bridge/view for Proposition 17.51 phrased with
`GateauxDifferentiableOn (fun x ↦ (f x : EReal).toReal) U`. -/
theorem continuousOn_interior_effectiveDomain_of_convexOn_toReal_gateauxDifferentiableOn
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f)) (U : Set H)
    (hU_nonempty : U.Nonempty) (hU_open : IsOpen U) (hU_dom : U ⊆ effectiveDomain f)
    (hgateaux : GateauxDifferentiableOn (fun x ↦ (f x : EReal).toReal) U) :
    ContinuousOn (fun x ↦ (f x : EReal).toReal) (interior (effectiveDomain f)) := by
  exact
    continuousOn_interior_effectiveDomain_of_convexOn_gateauxDifferentiableOn
      f hconv U hU_nonempty hU_open
      (gateauxDifferentiableAtOn_of_toReal_gateauxDifferentiableOn f hU_dom hgateaux)

end DifferentiabilityAndContinuity

end ERealFunction
