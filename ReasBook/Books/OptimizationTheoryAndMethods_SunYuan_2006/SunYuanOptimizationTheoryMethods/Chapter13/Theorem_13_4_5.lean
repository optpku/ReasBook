/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.NNReal.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5.Convergence

noncomputable section

open Filter Topology SunYuanProjection
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace AdaptivePenaltyNullSpaceMethod

variable {ambientDim constraintDim tangentDim : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin ambientDim)
local notation "Method" => AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim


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
      -- Halving a positive `liminf` gives a smaller positive candidate tail lower bound.
      simpa using half_lt_self hpos
    have hEvent :
        ∀ᶠ k : ℕ in atTop,
          Filter.liminf uNN Filter.atTop / 2 < uNN k := by
      -- The `NNReal` liminf API converts a positive liminf into an eventual strict lower bound.
      exact eventually_lt_of_lt_liminf hhalf ⟨0, by simp⟩
    have hEventReal :
        ∀ᶠ k : ℕ in atTop,
          ((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ) ≤ u k := by
      -- Transport the `NNReal` tail lower bound back to the original real sequence.
      filter_upwards [hEvent] with k hk
      have hkReal :
          ((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ) < u k := by
        exact_mod_cast hk
      exact le_of_lt hkReal
    exact
      h_noLower
        ⟨((Filter.liminf uNN Filter.atTop / 2 : NNReal) : ℝ), by positivity, hEventReal⟩
  have hCast : ((Filter.liminf uNN Filter.atTop : NNReal) : ℝ) = 0 := by
    exact_mod_cast hNN
  -- Identify the real liminf with the transported `NNReal` liminf.
  change Filter.liminf (fun k : ℕ ↦ ((uNN k : NNReal) : ℝ)) Filter.atTop = 0
  have hToReal :
      Filter.liminf (fun k : ℕ ↦ ((uNN k : NNReal) : ℝ)) Filter.atTop =
        ((Filter.liminf uNN Filter.atTop : NNReal) : ℝ) :=
    NNReal.toReal_liminf
  exact (by simpa [uNN] using hToReal.trans hCast)

/-- Helper for Chapter13 Theorem 13.4.5: a real-valued sequence that converges to a finite limit
cannot simultaneously tend to `atTop`. -/
private theorem not_tendstoAtTop_of_tendsto_nhds
    {u : ℕ → ℝ} {ℓ : ℝ}
    (hu : Tendsto u atTop (nhds ℓ)) :
    ¬ Tendsto u atTop atTop := by
  intro huTop
  -- Finite convergence yields an eventual upper bound near `ℓ + 1`.
  have hUpper : ∀ᶠ n : ℕ in atTop, u n < ℓ + 1 := by
    have hmem : ℓ ∈ Set.Iio (ℓ + 1) := by
      exact lt_add_of_pos_right ℓ zero_lt_one
    exact hu (isOpen_Iio.mem_nhds hmem)
  -- Tending to `atTop` yields the conflicting eventual lower bound `ℓ + 1 ≤ u n`.
  have hLower : ∀ᶠ n : ℕ in atTop, ℓ + 1 ≤ u n := by
    exact huTop (Filter.Ici_mem_atTop (ℓ + 1))
  have hImpossible : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hUpper, hLower] with n hnUpper hnLower
    exact not_lt_of_ge hnLower hnUpper
  rcases Filter.eventually_atTop.1 hImpossible with ⟨N, hN⟩
  exact hN N le_rfl

/-- Helper for Chapter13 Theorem 13.4.5: summability of the shifted reciprocal envelope series
forces its recorded partial sums to converge to a finite real number, so they cannot diverge to
`atTop`. -/
private theorem not_tendsto_partialSum_atTop_of_summable
    (method : Method)
    (hSummable : Summable (fun k : ℕ ↦ 1 / method.hessianNormEnvelope (k + 1))) :
    ¬ Tendsto method.hessianApproximationReciprocalEnvelopePartialSum atTop atTop := by
  let a : ℕ → ℝ := fun k ↦ 1 / method.hessianNormEnvelope (k + 1)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    exact one_div_nonneg.mpr (le_trans zero_lt_one.le (method.one_le_hessianNormEnvelope (k + 1)))
  have hRangeTendsto :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), a i) atTop (nhds (∑' k : ℕ, a k)) := by
    have hHasSum : HasSum a (∑' k : ℕ, a k) := hSummable.hasSum
    have hNatTendsto :
        Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, a i) atTop (nhds (∑' k : ℕ, a k)) := by
      exact (hasSum_iff_tendsto_nat_of_nonneg ha_nonneg _).1 hHasSum
    exact hNatTendsto.comp (tendsto_add_atTop_nat 1)
  have hPartialTendsto :
      Tendsto
        method.hessianApproximationReciprocalEnvelopePartialSum
        atTop
        (nhds (∑' k : ℕ, a k)) := by
    -- Normalize the recorded source-style partial sum to the standard `Finset.range` surface.
    convert hRangeTendsto using 1
    funext N
    rw [method.hessianApproximationReciprocalEnvelopePartialSum_eq, ← Nat.range_succ_eq_Icc_zero]
  exact not_tendstoAtTop_of_tendsto_nhds hPartialTendsto



/-- Theorem 13.4.5, first assertion. Divergence in (13.4.63) forces the
constraint and reduced-gradient residual to approach zero along a subsequence. -/
theorem liminf_stoppingResidual_eq_zero_of_eventually_constant_stageSigma
    (f : Point → ℝ) (S : Set Point) (method : Method)
    (h : method.ConvergenceData f S)
    (hdiv : Tendsto method.hessianApproximationReciprocalEnvelopePartialSum atTop atTop) :
    liminf (fun k : ℕ ↦ method.stoppingResidual (k + 1)) atTop = 0 := by
  exact liminf_eq_zero_of_noPositiveEventualLowerBound _
    (fun _ => method.stoppingResidual_nonneg _)
    (h.no_lower (fun hs => not_tendsto_partialSum_atTop_of_summable method hs hdiv))

/-- Theorem 13.4.5, second assertion. A uniform bound on the Hessian models and
a positive acceptance threshold give convergence on the full run. Boundedness already
implies the reciprocal-series condition of the first assertion. -/
theorem tendsto_stoppingResidual_zero_of_bounded_hessianApproximation
    (f : Point → ℝ) (S : Set Point) (method : Method)
    (h : method.ConvergenceData f S)
    (h_hessianApproximation_stages_bounded :
      Bornology.IsBounded (Set.range fun k : ℕ ↦ method.hessianApproximation (k + 1)))
    (h_beta0_pos : 0 < method.β₀) :
    Tendsto (fun k : ℕ ↦ method.stoppingResidual (k + 1)) atTop (nhds 0) :=
  h.convergence h_hessianApproximation_stages_bounded h_beta0_pos

end AdaptivePenaltyNullSpaceMethod
