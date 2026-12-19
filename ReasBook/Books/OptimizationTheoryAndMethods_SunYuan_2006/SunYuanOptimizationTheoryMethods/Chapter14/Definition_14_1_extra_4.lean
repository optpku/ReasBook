/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Instances.EReal.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_1
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_3
import SunYuanOptimizationTheoryMethods.Chapter14.OneSidedDirectionalDeriv
import ReasLib.Optimization.Optimality.NonsmoothStationarity
import Mathlib.Tactic.Recall

noncomputable section

open Filter
open scoped ClarkeDirectionalDerivative ClarkeDifferential

universe u

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- Domain sampling:
-- * primary domain: nonsmooth stationarity on real normed spaces
-- * sampled project owners: `HasOneSidedDirectionalDerivAt`, `oneSidedDirectionalDeriv`,
--   `clarkeDirectionalDeriv`, `clarkeDifferential`
-- * source-facing layer here: the three stationary-point predicates and their optimality bridges
-- * core/canonical owners reused here: the upstream one-sided directional derivative and Clarke
--   differential APIs
-- * bridge/view retained here: the lower Dini directional derivative, which is not already owned
--   upstream in this whole-space form
-- * primitive data vs derived API: stationarity uses the upstream derivative owners directly;
--   only `diniDirectionalDeriv` is introduced as new primitive data in this file

local notation "DualSpace" => StrongDual ℝ X

/-- The lower Dini directional derivative is the liminf of the positive difference quotient
`(f (x + t • d) - f x) / t` as `t → 0`, viewed in `EReal` so no finiteness hypothesis is
silently imposed. -/
def diniDirectionalDeriv (f : X → ℝ) (x d : X) : EReal :=
  Filter.liminf
    (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal))
    (nhdsWithin (0 : ℝ) (Set.Ioi 0))

/-- Unfolding formula for `diniDirectionalDeriv`. -/
theorem diniDirectionalDeriv_eq_liminf (f : X → ℝ) (x d : X) :
    diniDirectionalDeriv f x d =
      Filter.liminf
        (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := rfl

#check @_root_.IsDirectionalStationaryPoint

#check @_root_.isDirectionalStationaryPoint_iff

/-- Bridge reformulation of `IsDirectionalStationaryPoint` through the older whole-space
directional-differentiability owner `DirectionallyDifferentiableWithinAt Set.univ`. -/
theorem isDirectionalStationaryPoint_iff_directionallyDifferentiableWithinAt_univ
    {f : X → ℝ} {x : X} :
    IsDirectionalStationaryPoint f x ↔
      DirectionallyDifferentiableWithinAt Set.univ f ⟨x, by simp⟩ ∧
        ∀ d : X, 0 ≤ directionalDerivWithin Set.univ f ⟨x, by simp⟩ d := by
  rw [isDirectionalStationaryPoint_iff]
  constructor
  · intro h
    constructor
    · rw [directionallyDifferentiableWithinAt_univ_iff]
      intro d
      exact ⟨oneSidedDirectionalDeriv f x d, h.1 d⟩
    · intro d
      simpa [directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv] using h.2 d
  · intro h
    constructor
    · intro d
      rcases (directionallyDifferentiableWithinAt_univ_iff.mp h.1) d with ⟨f', hf'⟩
      have hf'' : oneSidedDirectionalDeriv f x d = f' := hf'.oneSidedDirectionalDeriv_eq
      simpa [hf''] using hf'
    · intro d
      simpa [directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv] using h.2 d

#check @_root_.IsDirectionalStationaryPoint.hasOneSidedDirectionalDerivAt

#check @_root_.IsDirectionalStationaryPoint.directionallyDifferentiableWithinAt_univ

#check @_root_.IsDirectionalStationaryPoint.nonneg_oneSidedDirectionalDeriv

#check @_root_.IsDirectionalStationaryPoint.nonneg_directionalDerivWithin_univ

#check @_root_.IsDiniStationaryPoint

recall _root_.isDiniStationaryPoint_iff {f : X → ℝ} {x : X} :
    IsDiniStationaryPoint f x ↔ ∀ d : X, 0 ≤ diniDirectionalDeriv f x d

/-- Every lower Dini directional derivative at a Dini stationary point is nonnegative. -/
theorem IsDiniStationaryPoint.nonneg_diniDirectionalDeriv
    {f : X → ℝ} {x d : X} (h : IsDiniStationaryPoint f x) :
    0 ≤ diniDirectionalDeriv f x d := h d

#check @_root_.IsClarkeStationaryPoint

#check @_root_.isClarkeStationaryPoint_iff

#check @_root_.IsClarkeStationaryPoint.nonneg_clarkeDirectionalDeriv

#check @_root_.isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential

/-- Helper for Chapter14 Definition 14.1-extra-4: positive times still approach `0`, so the
forward-time filter used in the Dini derivative is nontrivial. -/
lemma nhdsWithin_zero_Ioi_neBot :
    NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  -- The closure identity `closure (Ioi 0) = Ici 0` keeps `0` in the forward-time closure.
  rw [← mem_closure_iff_nhdsWithin_neBot]
  simp [closure_Ioi]

/-- Helper for Chapter14 Definition 14.1-extra-4: along any forward ray from a local minimizer,
the positive difference quotient is eventually nonnegative. -/
lemma eventually_nonneg_positive_differenceQuotient_of_isLocalMin
    {f : X → ℝ} {x d : X} (h_min : IsLocalMin f x) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 : EReal) ≤ (((f (x + t • d) - f x) / t : ℝ) : EReal) := by
  have h_ray_tendsto :
      Tendsto (fun t : ℝ ↦ x + t • d) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
    -- The ray map is continuous at `0`, so pulling back the local-minimum neighborhood is valid.
    have h_smul_tendsto :
        Tendsto (fun t : ℝ ↦ t • d) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 • d)) := by
      simpa using!
        (((continuous_id.smul continuous_const).continuousAt.continuousWithinAt
          : ContinuousWithinAt (fun t : ℝ ↦ t • d) (Set.Ioi 0) 0).tendsto)
    simpa using tendsto_const_nhds.add h_smul_tendsto
  have h_values :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f x ≤ f (x + t • d) :=
    h_ray_tendsto h_min
  -- On positive times, nonnegative numerator and denominator force a nonnegative quotient.
  filter_upwards [h_values, self_mem_nhdsWithin] with t ht_value ht_pos
  have hquot_nonneg : 0 ≤ (f (x + t • d) - f x) / t := by
    exact div_nonneg (sub_nonneg.mpr ht_value) ht_pos.le
  exact_mod_cast hquot_nonneg

/-- Helper for Chapter14 Definition 14.1-extra-4: restricting a local minimizer to the forward
ray `t ↦ x + t • d` yields a local minimum on `Ici 0` at `0`. -/
lemma isLocalMinOn_ray_Ici_of_isLocalMin
    {f : X → ℝ} {x d : X} (h_min : IsLocalMin f x) :
    IsLocalMinOn (fun t : ℝ ↦ f (x + t • d)) (Set.Ici 0) 0 := by
  let ray : ℝ → X := fun t ↦ x + t • d
  have h_ray_cont : ContinuousOn ray (Set.Ici 0) := by
    -- The ray map is affine, hence continuous on every set.
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have h_min_ray : IsLocalMin f (ray 0) := by
    -- The ray starts at `x`, so the ambient local minimum is still based at the ray origin.
    simpa [ray] using h_min
  -- Compose the ambient local minimum with the continuous ray, then restrict to forward times.
  convert
    h_min_ray.comp_continuousOn (s := Set.Ici 0) h_ray_cont (show 0 ≤ (0 : ℝ) from le_rfl) using 1
  funext t
  simp [ray, Function.comp]

/-- Helper for Chapter14 Definition 14.1-extra-4: a whole-space local Lipschitz bound at `x`
induces the within-`Set.univ` Lipschitz hypothesis needed by the Chapter 14 Clarke API. -/
lemma locallyLipschitzWithinAt_univ_of_locallyLipschitzAt
    {f : X → ℝ} {x : X} (h_local : LocallyLipschitzAt f x) :
    LocallyLipschitzWithinAt Set.univ f ⟨x, Set.mem_univ x⟩ := by
  rcases locallyLipschitzAt_iff.mp h_local with ⟨ε, hε, K, hK⟩
  -- The same closed-ball witness works verbatim inside the whole-space within filter.
  refine ⟨K, Metric.closedBall x ε, ?_, hK⟩
  simpa using (Metric.closedBall_mem_nhds x hε)

/-- Helper for Chapter14 Definition 14.1-extra-4: under local Lipschitz control, the lower Dini
directional derivative is bounded above by the Clarke directional derivative. -/
lemma diniDirectionalDeriv_le_clarkeDirectionalDeriv_of_locallyLipschitzAt
    {f : X → ℝ} {x d : X} (h_local : LocallyLipschitzAt f x) :
    diniDirectionalDeriv f x d ≤ fᵒ(x; d) := by
  let q : ℝ → EReal := fun t ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal)
  let l : Filter ℝ := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let xuniv : Set.univ := ⟨x, Set.mem_univ x⟩
  have hlocalWithin : LocallyLipschitzWithinAt Set.univ f xuniv :=
    locallyLipschitzWithinAt_univ_of_locallyLipschitzAt h_local
  have hupper_le :
      upperDiniDirectionalDerivWithin Set.univ f xuniv d ≤
        clarkeDirectionalDerivWithin Set.univ f xuniv d :=
    upperDiniDirectionalDerivWithin_le_clarkeDirectionalDerivWithin hlocalWithin
  haveI : NeBot l := nhdsWithin_zero_Ioi_neBot
  have hliminf_le : Filter.liminf q l ≤ Filter.limsup q l := by
    -- The same forward-time quotient admits the standard `liminf ≤ limsup` comparison.
    exact liminf_le_limsup
  have hcompare :
      Filter.limsup q l ≤ fᵒ(x; d) := by
    -- In the whole-space case, the upper-Dini owner is exactly the same limsup quotient.
    simpa [clarkeDirectionalDeriv, upperDiniDirectionalDerivWithin_eq_limsup, q, l] using hupper_le
  calc
    diniDirectionalDeriv f x d = Filter.liminf q l := by
      rfl
    _ ≤ Filter.limsup q l := hliminf_le
    _ ≤ fᵒ(x; d) := hcompare

/-- Helper for Chapter14 Definition 14.1-extra-4: the function `x ↦ min x 0` has lower Dini
directional derivative `-1` at `0` in direction `-1`. -/
lemma diniDirectionalDeriv_min_zero_at_zero_neg_one :
    diniDirectionalDeriv (fun x : ℝ ↦ min x 0) 0 (-1) = ((-1 : ℝ) : EReal) := by
  let q : ℝ → EReal :=
    fun t ↦ ((((min (0 + t • (-1 : ℝ)) 0) - min (0 : ℝ) 0) / t : ℝ) : EReal)
  haveI : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_zero_Ioi_neBot
  have hq :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), q t = (((-1 : ℝ) : ℝ) : EReal) := by
    -- For positive `t`, the ray stays on the negative half-line, so the quotient is literally `-1`.
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hneg : -t ≤ 0 := neg_nonpos.mpr ht.le
    have hmin : min (-t) 0 = -t := min_eq_left hneg
    have hmin0 : min (0 : ℝ) 0 = 0 := by
      simp
    have hsmul : t • (-1 : ℝ) = -t := by
      ring
    have hquot :
        ((min (0 + t • (-1 : ℝ)) 0 - min (0 : ℝ) 0) / t : ℝ) = -1 := by
      calc
        ((min (0 + t • (-1 : ℝ)) 0 - min (0 : ℝ) 0) / t : ℝ)
            = ((min (-t) 0 - 0) / t : ℝ) := by
                rw [hsmul, hmin0]
                ring_nf
        _ = ((-t) / t : ℝ) := by
              rw [hmin]
              ring
        _ = (-1 : ℝ) := by
              field_simp [ht_ne]
    change ((((min (0 + t • (-1 : ℝ)) 0) - min (0 : ℝ) 0) / t : ℝ) : EReal) = ((-1 : ℝ) : EReal)
    exact_mod_cast hquot
  -- Replace the quotient by the eventual constant value and evaluate the liminf of a constant.
  calc
    diniDirectionalDeriv (fun x : ℝ ↦ min x 0) 0 (-1)
        = Filter.liminf q (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
            rfl
    _ = Filter.liminf (fun _ : ℝ ↦ (((-1 : ℝ) : ℝ) : EReal))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
            exact liminf_congr hq
    _ = (((-1 : ℝ) : ℝ) : EReal) := by
          simpa using (liminf_const (f := nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (((( -1 : ℝ) : ℝ) : EReal)))

#check @_root_.IsLocalMin.isDiniStationaryPoint

#check @_root_.IsLocalMin.isDirectionalStationaryPoint

#check @_root_.IsDiniStationaryPoint.isClarkeStationaryPoint

#check @_root_.IsLocalMin.isClarkeStationaryPoint

#check @_root_.IsLocalMax.isClarkeStationaryPoint

#check @_root_.IsLocalExtr.isClarkeStationaryPoint

#check @_root_.exists_clarkeStationaryPoint_not_diniStationaryPoint

end
