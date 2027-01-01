/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.Projection
import ReasLib.Optimization.BFGS.ScalarTest

namespace BFGS
open Projection Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]

/-- p 0 encodes δ at index −1. The next orientation reverses the quarter-turn. -/
structure ProjectionRun (o : ℕ → Orientation ℝ V (Fin 2)) (g x : ℕ → V)
    (δ p : ℕ → ℝ) : Prop where
  alt : ∀ k, o (k + 1) = -o k
  start : g 0 ≠ 0
  zero : p 0 = 0
  prev : ∀ k, p (k + 1) = δ k
  positive : ∀ k, 0 ≤ δ k
  distinct : ∀ k, δ k ≠ p k
  points : ∀ k, x k = point (o k) (g k) (δ k)
  proj : ∀ k, let u := point (o k) (g k) (p k)
              g (k + 1) = x k - (inner ℝ u (x k) / ‖u‖ ^ 2) • u

namespace ProjectionRun
variable {o : ℕ → Orientation ℝ V (Fin 2)} {g x : ℕ → V} {δ p : ℕ → ℝ}
  (h : ProjectionRun o g x δ p)
include h

theorem closed (k : ℕ) (hg : g k ≠ 0) :
    g (k + 1) = step (o k) (g k) (p k) (δ k) := by
  rw [h.proj k, h.points k]
  exact projection _ _ _ _ hg

theorem nonzero (k : ℕ) : g k ≠ 0 := by
  induction k with
  | zero => exact h.start
  | succ k ih =>
    apply norm_pos_iff.mp
    rw [h.closed k ih, step_norm]
    exact mul_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr (h.distinct k)))
      (by positivity)) (norm_pos_iff.mpr ih)

theorem contraction (k : ℕ) :
    ‖g (k + 1)‖ / ‖g k‖ = |δ k - p k| / Real.sqrt (1 + p k ^ 2) := by
  rw [h.closed k (h.nonzero k), step_norm, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (h.nonzero k))]

theorem geometry :
    x 1 - x 0 ∈ Submodule.span ℝ {g 0} ∧
    (∀ k, inner ℝ (g (k + 1)) (x (k + 1) - x k) = 0) ∧
    (∀ k, g (k + 2) ∈ Submodule.span ℝ {g (k + 1) - g k}) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h.points 1, h.points 0, h.closed 0 h.start, h.zero, h.alt 0]
    exact first _ _ _ _
  · intro k
    rw [h.points (k + 1), h.points k, h.closed k (h.nonzero k), h.alt k]
    exact orthogonal _ _ _ _ _
  · intro k
    rw [h.closed (k + 1) (h.nonzero _), h.closed k (h.nonzero k), h.alt k, h.prev k]
    exact parallel _ _ _ _ _

theorem errors (k : ℕ) :
    ‖x k‖ = Real.sqrt (1 + δ k ^ 2) * ‖g k‖ ∧ ‖g k - x k‖ = δ k * ‖g k‖ := by
  rw [h.points k]
  exact ⟨point_norm _ _ _, perturbation _ _ _ (h.positive k)⟩

/-- Connect Lemma 2 directly to the scalar hypotheses of Lemma 3. -/
theorem scalar (hs : Tendsto δ atTop (𝓝 0)) :
    ScalarData (fun k => ‖x k‖) (fun k => ‖g k‖) δ := by
  refine ⟨fun k => norm_pos_iff.mpr (h.nonzero k), ?_, hs, ?_⟩
  · intro k
    rw [h.contraction (k + 1), h.prev k]
  filter_upwards [(hs.pow 2).eventually_le_const (show (0 : ℝ) ^ 2 < 3 by norm_num)] with k hk
  rw [(h.errors k).1]
  constructor
  · apply le_trans (show ‖g k‖ / 2 ≤ 1 * ‖g k‖ by linarith [norm_nonneg (g k)])
    exact mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr
      (by linarith [sq_nonneg (δ k)])) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
      ⟨by norm_num, by linarith⟩) (norm_nonneg _)

end ProjectionRun
end BFGS
