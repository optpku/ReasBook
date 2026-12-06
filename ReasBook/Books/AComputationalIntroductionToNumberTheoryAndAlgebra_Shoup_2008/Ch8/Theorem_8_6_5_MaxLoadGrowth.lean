/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The growth scale `log n / log log n` of the maximum load of `n` balls in `n` bins

Concrete non-Prop data of `Theorem 8.6.5`: the asymptotic scale against which the expected
maximum load is bounded, together with the fact that the source's `(1 + o(1))` multiplicative
error tends to `1` along this scale.
-/

open Filter Topology

public section

namespace BallsAndBins

/-- The leading growth `log n / log log n` of the maximum load of `n` balls in `n` bins. -/
noncomputable def expectedMaxLoadSlope (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))

/-- The `(1 + o(1))` error term of the source statement: the factor `1 + e n` converges to `1`
as `n → ∞`. -/
theorem tendsto_one_add_slopeError {e : ℕ → ℝ} (he : Tendsto e atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ 1 + e n) atTop (nhds 1) := by
      have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
      simpa only [add_zero] using hconst.add he

/-- The excess of `(1 + e n) * expectedMaxLoadSlope n` over the slope, divided by
the slope, tends to zero. This is the relative error in the source's `(1 + o(1))` factor. -/
theorem tendsto_slopeError_gap {e : ℕ → ℝ} (he : Tendsto e atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
      ((1 + e n) * expectedMaxLoadSlope n - expectedMaxLoadSlope n) /
        expectedMaxLoadSlope n) atTop (nhds 0) := by
        have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        apply he.congr'
        filter_upwards [hlog.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
        have hpos : 0 < expectedMaxLoadSlope n := by
          unfold expectedMaxLoadSlope
          exact div_pos (zero_lt_one.trans hn) (Real.log_pos hn)
        symm
        rw [add_mul, one_mul, add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']

end BallsAndBins

end
