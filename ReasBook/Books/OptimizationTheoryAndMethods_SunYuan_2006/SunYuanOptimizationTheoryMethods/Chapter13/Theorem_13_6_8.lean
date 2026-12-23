/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_6_8.Stationary

/-!
# Sun–Yuan, Theorem 13.6.8

The positive and zero tolerance conclusions use the same contradiction.
On a tail bounded away from stationarity, the penalty stabilizes and the
prediction is bounded below by a fixed positive multiple of the radius.
Lemma 13.6.7 forces the radius to shrink to zero. The model error is quadratic,
so every sufficiently late step keeps or increases the radius.

The algorithm data in `ActualAlgorithmRun.Source` spell out the merit function,
the multiplier, Step 3, and the two-sided choice (13.3.25). Assumption 13.6.2
alone does not specify the trial reduction. `ActualAlgorithmRun.Regular`
records quantitative smoothness on the compact set.
-/

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

namespace PowellYuanTrustRegionMethod

variable {m n : ℕ}

local notation "Pt" => EuclideanSpace ℝ (Fin n)
local notation "Ct" => EuclideanSpace ℝ (Fin m)
local notation "Jac" => Matrix (Fin n) (Fin m) ℝ
local notation "Hess" => Matrix (Fin n) (Fin n) ℝ
local notation "Run" => @ActualAlgorithmRun m n

/-- Helper for Chapter13 Theorem 13.6.8: a nonnegative real sequence whose tail is not bounded
below by any positive constant has `Filter.liminf` equal to `0`. -/
private theorem liminf_eq_zero_of_noPositiveEventualLowerBound
    (u : ℕ → ℝ)
    (hu_nonneg : ∀ k : ℕ, 0 ≤ u k)
    (h_noLower :
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ ≤ u k) :
    Filter.liminf u Filter.atTop = 0 := by
  let uNN : ℕ → NNReal := fun k ↦ ⟨u k, hu_nonneg k⟩
  have hNN : Filter.liminf uNN Filter.atTop = 0 := by
    by_contra hliminf
    have hpos : 0 < Filter.liminf uNN Filter.atTop := by
      exact pos_iff_ne_zero.mpr hliminf
    have hhalf :
        Filter.liminf uNN Filter.atTop / 2 <
          Filter.liminf uNN Filter.atTop := by
      -- A positive liminf forces an eventually positive tail, contradicting `h_noLower`.
      simpa using half_lt_self hpos
    have h_event :
        ∀ᶠ k : ℕ in atTop,
          Filter.liminf uNN Filter.atTop / 2 < uNN k := by
      exact eventually_lt_of_lt_liminf hhalf ⟨0, by simp⟩
    have h_event_real :
        ∀ᶠ k : ℕ in atTop,
          ((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ) ≤ u k := by
      -- Convert the eventual `NNReal` lower bound back to the original real sequence.
      filter_upwards [h_event] with k hk
      have hk' :
          ((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ) < u k := by
        exact_mod_cast hk
      exact le_of_lt hk'
    exact
      h_noLower
        ⟨((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ), by positivity, h_event_real⟩
  have hCast : ((Filter.liminf uNN Filter.atTop : NNReal) : ℝ) = 0 := by
    exact_mod_cast hNN
  change Filter.liminf (fun k : ℕ ↦ ((uNN k : NNReal) : ℝ)) Filter.atTop = 0
  simpa [uNN] using
    (NNReal.toReal_liminf.trans hCast)


namespace ActualAlgorithmRun

variable {r : @ActualAlgorithmRun m n} {h : r.satisfiesAssumption1362} {s : r.Source h}


/-- The two shifted estimates used in (13.6.59)–(13.6.62). The actual
reduction formula and agreement estimates are supplied by `Source` and
`Regular`. Neither termination nor a liminf conclusion is used. -/
theorem shiftedCore_of_satisfiesAssumption1362_of_eventuallyProjectedGradientResidualLower
    (method : Run) (h1362 : method.satisfiesAssumption1362)
    {source : method.Source h1362} (d : Regular source) (hn : ¬ method.finitelyTerminates)
    {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ᶠ k : ℕ in atTop, ε ≤ method.projectedGradientResidualAt (k + 1)) :
    Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) ∧
      ∀ᶠ k : ℕ in atTop, method.tau2 ≤ method.ratio (k + 1) := by
  have hfull : ∀ᶠ k : ℕ in atTop, ε ≤ method.projectedGradientResidualAt k := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hr
    filter_upwards [eventually_ge_atTop (N + 1)] with k hk
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hN (k - 1) (by omega)
  have ht := (d.limits hn hε hfull).1
  obtain ⟨σ, α, hσ, hα, he⟩ := d.stable_and_predicted hn hε hfull
  have hgood := d.good_steps hn hσ hα (he.mono fun _ hx => hx.2.1) ht
  refine ⟨ht.comp (tendsto_add_atTop_nat 1), ?_⟩
  exact (tendsto_add_atTop_nat 1).eventually
    ((hgood.and he).mono fun _ hk => hk.1 hk.2.2.2)

/-- The contradiction in (13.6.59)–(13.6.62) works for an eventual lower
bound and is independent of the choice of a positive stopping tolerance. -/
theorem Regular.no_positive_tail (d : Regular s) (hn : ¬ r.finitelyTerminates)
    {ε : ℝ} (hε : 0 < ε) (hr : ∀ᶠ k in atTop, ε ≤ r.projectedGradientResidualAt k) :
    False := by
  obtain ⟨ht, hgood⟩ :=
    shiftedCore_of_satisfiesAssumption1362_of_eventuallyProjectedGradientResidualLower
      r h d hn hε ((tendsto_add_atTop_nat 1).eventually hr)
  apply TrustRegion.not_eventually_nondecreasing
    (Eventually.of_forall fun k => r.radius_pos (k+1) (by omega)) ht
  filter_upwards [hgood] with k hk
  exact r.radius_grows (by omega) (r.active hn (by omega)) hk

end ActualAlgorithmRun

/-- A positive tolerance turns the alternative into finite termination. -/
theorem finitelyTerminates_of_zero_direction_or_liminf_eq_zero
    (method : @TerminationRun m n) (htol : 0 < method.tolerance)
    (hResidualCobounded :
      Filter.atTop.IsCoboundedUnder (· ≥ ·)
        (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)))
    (hAlternative : (∃ k : ℕ, 1 ≤ k ∧ method.direction k = 0) ∨
        Filter.liminf (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)) atTop = 0) :
    method.finitelyTerminates := by
  rcases hAlternative with ⟨k, hk, hd⟩|hl
  · exact ⟨k, hk, method.direction_zero_terminated k hk hd⟩
  by_contra hn
  have hlo : ∀ᶠ k : ℕ in atTop, method.tolerance ≤ method.projectedGradientResidualAt (k+1) := by
    filter_upwards with k
    have hk : 1 ≤ k+1 := by omega
    rw [← method.stoppingResidual_eq_projectedGradientResidual _ hk]
    exact le_of_not_ge fun hstop => hn ⟨_, hk, hstop⟩
  exact htol.not_ge ((le_liminf_of_le hResidualCobounded hlo).trans hl.le)

/-- sun_yuan_otm_ch13_theorem_13_6_8_0592

With a positive tolerance Algorithm 13.6.1 terminates after finitely many steps. -/
theorem finitelyTerminates_of_satisfiesAssumption1362
    (method : Run) (h1362 : method.satisfiesAssumption1362)
    {s : method.Source h1362} (d : ActualAlgorithmRun.Regular s)
    (htol : 0 < method.tolerance) : method.finitelyTerminates := by
  by_contra hn
  exact d.no_positive_tail hn htol (method.residual_lower hn)

/-- With the tolerance test removed, either a zero direction occurs or the
liminf in (13.6.58) is zero. -/
theorem zero_direction_or_liminf_eq_zero_of_satisfiesAssumption1362
    (method : @NoStep2Run m n) (h1362 : method.satisfiesAssumption1362)
    {s : method.toActualAlgorithmRun.Source h1362} (d : ActualAlgorithmRun.Regular s) :
    (∃ k : ℕ, 1 ≤ k ∧ method.direction k = 0) ∨
      Filter.liminf (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)) atTop = 0 := by
  by_cases hn : method.finitelyTerminates
  · obtain ⟨k, hk, ht⟩ := hn
    exact .inl ⟨k, hk, by
      by_contra hne
      exact method.nonzero_direction_not_terminated k hk hne ht⟩
  right
  apply liminf_eq_zero_of_noPositiveEventualLowerBound _
    (fun k => projectedGradientResidual_nonneg _ _)
  rintro ⟨δ, hδ, he⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  apply d.no_positive_tail hn hδ
  refine eventually_atTop.mpr ⟨N + 1, ?_⟩
  rintro (_ | i) hi
  · omega
  exact hN i (by omega)

theorem NoStep2Run.stationary_of_zero_direction (method : @NoStep2Run m n)
    {h1362 : method.satisfiesAssumption1362}
    (s : method.toActualAlgorithmRun.Source h1362)
    {k : ℕ} (hk : 1 ≤ k) (hd : method.direction k = 0) :
    method.iterate k ∈ method.stationaryPoints s.objective := by
  have hstop := method.direction_zero_terminated k hk hd
  rw [terminatedAt, powellYuanTerminated, method.stoppingResidual_eq_projectedGradientResidual _ hk,
    method.tolerance_zero, projectedGradientResidualAt_eq, projectedGradientProjectorAt_eq,
    method.constraintResidual_eq_at hk, method.constraintJacobian_eq_at hk,
    method.gradient_eq_at hk] at hstop
  have hx := h1362.iterate_mem_omega k hk
  refine method.mem_stationaryPoints_of_feasible_projectorGradient_eq_zero s.objective ?_
    ?_ (s.has_gradient _ hx).gradient (s.has_jacobian _ hx).fderiv
  · have hc : method.constraintResidualAt (method.iterate k) = 0 :=
      norm_eq_zero.mp (le_antisymm ((le_add_of_nonneg_right (norm_nonneg _)).trans hstop) (norm_nonneg _))
    rw [ConstrainedOptimizationProblem.mem_iff]
    constructor
    · intro i hi
      simp [constrainedOptimizationProblem, hc]
    · intro i hi
      exact False.elim hi
  · exact norm_eq_zero.mp (le_antisymm ((le_add_of_nonneg_left (norm_nonneg _)).trans hstop) (norm_nonneg _))

/-- The source-facing stationary-point conclusion, including the zero-step
case. The nonterminating case retains an actual convergent subsequence. -/
theorem stationary_or_accumulation_of_satisfiesAssumption1362
    (method : @NoStep2Run m n) (h1362 : method.satisfiesAssumption1362)
    {s : method.toActualAlgorithmRun.Source h1362} (d : ActualAlgorithmRun.Regular s) :
    (∃ k, 1 ≤ k ∧ method.direction k = 0 ∧
      method.iterate k ∈ method.stationaryPoints s.objective) ∨
    ∃ x ∈ method.stationaryPoints s.objective, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => method.iterate (φ i + 1)) atTop (nhds x) := by
  rcases zero_direction_or_liminf_eq_zero_of_satisfiesAssumption1362 method h1362 d with
    ⟨k, hk, hd⟩ | hl
  · exact .inl ⟨k, hk, hd, method.stationary_of_zero_direction s hk hd⟩
  exact .inr (method.existsStationaryAccumulationPoint_of_liminf_eq_zero
    s.objective h1362 s.gradient_cont s.constraint_cont s.jacobian_cont
    (fun x hx => (s.has_gradient x hx).gradient) (fun x hx => (s.has_jacobian x hx).fderiv) hl)

/-- Theorem 13.6.8 for twice continuously differentiable input data. -/
theorem finitelyTerminates_of_satisfiesAssumption1362_of_C2 (method : Run)
    (h1362 : method.satisfiesAssumption1362)
    (s : method.Source h1362) (hs : s.C2)
    (htol : 0 < method.tolerance) : method.finitelyTerminates := by
  obtain ⟨d⟩ := s.regular hs.1 hs.2
  exact finitelyTerminates_of_satisfiesAssumption1362 method h1362 d htol

/-- With the Step-2 tolerance removed, a zero direction gives a KKT point.
otherwise (13.6.58) holds and the iterates have a KKT accumulation point. -/
theorem zero_direction_or_stationary_limit_of_C2 (method : @NoStep2Run m n)
    (h1362 : method.satisfiesAssumption1362)
    (s : method.toActualAlgorithmRun.Source h1362) (hs : s.C2) :
    (∃ k, 1 ≤ k ∧ method.direction k = 0 ∧
      method.iterate k ∈ method.stationaryPoints s.objective) ∨
    (Filter.liminf (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)) atTop = 0 ∧
      ∃ x ∈ method.stationaryPoints s.objective, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i => method.iterate (φ i + 1)) atTop (nhds x)) := by
  obtain ⟨d⟩ := s.regular hs.1 hs.2
  rcases zero_direction_or_liminf_eq_zero_of_satisfiesAssumption1362 method h1362 d with
    ⟨k, hk, hd⟩ | hl
  · exact .inl ⟨k, hk, hd, method.stationary_of_zero_direction s hk hd⟩
  exact .inr ⟨hl, method.existsStationaryAccumulationPoint_of_liminf_eq_zero
    s.objective h1362 s.gradient_cont s.constraint_cont s.jacobian_cont
    (fun x hx => (s.has_gradient x hx).gradient) (fun x hx => (s.has_jacobian x hx).fderiv) hl⟩

end PowellYuanTrustRegionMethod

end
