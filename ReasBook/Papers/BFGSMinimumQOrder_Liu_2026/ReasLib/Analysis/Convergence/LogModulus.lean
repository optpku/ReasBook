/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Analysis.Convergence.QOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Topology QConvergence
noncomputable section
namespace BFGS

def logModulus (t : ℝ) := 1 / Real.log (Real.exp 1 + 1 / t)

theorem logModulus_pos {t : ℝ} (ht : 0 < t) : 0 < logModulus t := by
  have he := Real.add_one_le_exp 1
  exact one_div_pos.mpr (Real.log_pos (by linarith [one_div_pos.mpr ht]))

theorem logModulus_zero : Tendsto logModulus (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp 1 + 1 / t) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_const_nhds.add_atTop tendsto_inv_nhdsGT_zero
  have hl : Tendsto (fun t : ℝ => Real.log (Real.exp 1 + 1 / t)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp h
  refine hl.inv_tendsto_atTop.congr' (Eventually.of_forall ?_)
  intro t
  exact (one_div _).symm

theorem power_log_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => t ^ r / logModulus t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun t : ℝ => t ^ r) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using ht.rpow_const (Or.inr hr.le)
  have hl : Tendsto (fun t : ℝ => Real.log (Real.exp 1 * t + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ht.const_mul (Real.exp 1)).add_const 1).log (by simp)
  have h := (hl.mul hp).sub (tendsto_log_mul_rpow_nhdsGT_zero hr)
  rw [zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : 0 < t := ht'
  have he : Real.exp 1 + 1 / t = (Real.exp 1 * t + 1) / t := by
    rw [add_div, mul_div_cancel_right₀ _ ht0.ne']
  rw [logModulus, he, Real.log_div (by positivity) ht0.ne', one_div, div_inv_eq_mul]
  ring

def UnboundedOften (a : ℕ → ℝ) := ∀ M : ℝ, ∃ᶠ k in atTop, M < a k

variable {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {z : E}

def normalized (x : ℕ → E) (z : E) (k : ℕ) :=
  error x z (k + 1) / (error x z k * logModulus (error x z k))

/-- The implication used in cor:adjacent-order, for any sequence. -/
theorem adjacent_order (hs : IsSuperlinear x z) (hu : UnboundedOften (normalized x z)) :
    order x z = 1 := by
  rw [order_eq_one_iff]
  constructor
  · refine ⟨hs.1, hs.2.1, le_rfl, ?_⟩
    simpa only [Real.rpow_one] using hs.2.2.isBigO
  intro p hp h
  obtain ⟨_, _, _, C, hC, hbound⟩ := (hasOrderAtLeast_iff _ _ _).mp h
  have hpos : ∀ᶠ k in atTop, 0 < error x z k := by
    filter_upwards [hs.2.1] with k hk
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  have he : Tendsto (error x z) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos⟩
    unfold error
    simpa using (hs.1.sub_const z).norm
  have ht := ((power_log_zero (sub_pos.mpr hp)).comp he).const_mul C
  rw [mul_zero] at ht
  obtain ⟨k, hk, h1, h2, h3⟩ := ((hu 1).and_eventually
    (hpos.and (hbound.and (ht.eventually_lt_const zero_lt_one)))).exists
  have hw := logModulus_pos h1
  have h4 := (lt_div_iff₀ (mul_pos h1 hw)).mp hk
  change C * (error x z k ^ (p - 1) / logModulus (error x z k)) < 1 at h3
  rw [← mul_div_assoc, div_lt_iff₀ hw] at h3
  rw [Real.rpow_sub_one h1.ne', ← mul_div_assoc, div_lt_iff₀ h1] at h3
  linarith

/-- The subsequence in thm:fixed-sextic suffices for cor:fixed-sextic-order. -/
theorem fixed_sextic_order (hs : IsSuperlinear x z) {s : ℕ → ℕ}
    (hi : StrictMono s) (hu : Tendsto (normalized x z ∘ s) atTop atTop) :
    order x z = 1 := by
  apply adjacent_order hs
  intro M
  exact hi.tendsto_atTop.frequently (hu.eventually (eventually_gt_atTop M)).frequently

end BFGS
