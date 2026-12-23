/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_3
import ReasLib.Analysis.Calculus.LocalExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Sun–Yuan 2.4.3 for a locally smooth function

The proof on pp. 96–97 majorizes errors by powers with exponents satisfying
the characteristic recurrence. Transfer that root-rate estimate to the germ
by controlling each three-point window before invoking convergence.
-/

open Filter Topology

theorem quadraticInterpolation_local_convergenceNeighborhood
    (φ : ℝ → ℝ) (z : ℝ)
    (hf : ContDiffAt ℝ 4 φ z) (hz : deriv φ z = 0) (hn : iteratedDeriv 2 φ z ≠ 0) :
    ∃ δ, QuadraticInterpolationConvergenceNeighborhood φ z δ := by
  obtain ⟨ψ, hψ, heq⟩ := ContDiffAt.exists_contDiff_eventuallyEq (n := 4) hf
  have hz' := heq.deriv.eq_of_nhds.trans hz
  have hn' : iteratedDeriv 2 ψ z ≠ 0 := by rwa [(heq.iteratedDeriv 2).eq_of_nhds]
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp heq
  obtain ⟨r, hr, m, hm, L, hL, _, _, hbound⟩ :=
    quadraticInterpolationLocalDerivativeBounds hψ hn'
  obtain ⟨ε, hε, hconv⟩ := quadraticInterpolation_hasConvergenceRateOfOrder ψ z hψ hz' hn'
  let K := 8 * L / m
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := min ε (min r (min s (1 / K)))
  have hδ : 0 < δ := lt_min hε (lt_min hr (lt_min hs (by positivity)))
  have same {x : ℝ} (hx : |x - z| < δ) : ψ x = φ x := by
    apply he
    rw [Real.dist_eq]
    exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hx).2).2).1
  have small {x : ℝ} (hx : |x - z| < δ) : |x - z| < r :=
    (lt_min_iff.mp (lt_min_iff.mp hx).2).1
  refine ⟨δ, hδ, ?_⟩
  intro a b c α ha hb hc hv
  have step (k : ℕ) (hx : |α k - z| < δ) (hy : |α (k+1) - z| < δ)
      (hw : |α (k+2) - z| < δ) :
      α (k+3) = quadraticInterpolationStep ψ (α k) (α (k+1)) (α (k+2)) := by
    have h : α (k+3) = quadraticInterpolationStep φ (α k) (α (k+1)) (α (k+2)) :=
      quadraticInterpolationSequence_step_eq φ a b c k
    simp only [h, quadraticInterpolationStep, quadraticInterpolationStepNumerator,
      quadraticInterpolationStepDenominator, same hx, same hy, same hw]
  have win (k : ℕ) : |α k - z| < δ ∧ |α (k+1) - z| < δ ∧ |α (k+2) - z| < δ := by
    induction k with
    | zero => exact ⟨ha, hb, hc⟩
    | succ k ih =>
      obtain ⟨hx, hy, hw⟩ := ih
      refine ⟨hy, hw, ?_⟩
      change |α (k+3) - z| < δ
      rw [step k hx hy hw, abs_sub_comm]
      have h := StepDenominator.quadraticInterpolationStepAbsError_le_maxSq_ofLocalThirdBound
        (hv.left_ne_middle k) (hv.left_ne_right k) (hv.middle_ne_right k)
        hψ hz' hm hbound (small hx) (small hy) (small hw)
      let B := max |α k - z| (max |α (k+1) - z| |α (k+2) - z|)
      have hb0 : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
      have hbδ : B < δ := max_lt hx (max_lt hy hw)
      have hbK : B < 1 / K := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hbδ).2).2).2
      apply h.trans_lt
      calc
        K * B ^ 2 = B * K * B := by ring
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hK).mp hbK).le hb0
        _ < δ := by simpa using hbδ
  have stay (k : ℕ) := (win k).1
  have valid : IsValidQuadraticInterpolationRun ψ z α := by
    refine ⟨hv.left_ne_middle, hv.left_ne_right, hv.middle_ne_right, fun k => ?_⟩
    simp only [quadraticInterpolationStepDenominator, same (stay k), same (stay (k+1)),
      same (stay (k+2))]
    exact hv.stepDenominator_ne_zero k
  let β := quadraticInterpolationSequence ψ a b c
  have agree : α = β := by
    funext k
    have aux (n : ℕ) : α n = β n ∧ α (n+1) = β (n+1) ∧ α (n+2) = β (n+2) := by
      induction n with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ n ih =>
        refine ⟨ih.2.1, ih.2.2, ?_⟩
        change α (n+3) = β (n+3)
        rw [step n (stay _) (stay _) (stay _), ih.1, ih.2.1, ih.2.2]
        exact (quadraticInterpolationSequence_step_eq ψ a b c n).symm
    exact (aux k).1
  rw [agree] at valid ⊢
  exact hconv a b c (lt_min_iff.mp ha).1 (lt_min_iff.mp hb).1 (lt_min_iff.mp hc).1 valid
