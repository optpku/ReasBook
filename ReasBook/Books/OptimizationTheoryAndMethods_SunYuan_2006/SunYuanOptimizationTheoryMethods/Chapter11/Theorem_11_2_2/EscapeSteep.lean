/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.EscapeLift
import ReasLib.Optimization.LineSearch.EscapingGradient.Steps

/-! # A steepest descent run with a unique optimum and unique exact steps -/

noncomputable section

open Filter Real

namespace VariableEliminationMethod.Escape

/-- The additional properties of a planar example before lifting. -/
structure Steep (A : Search) : Prop where
  smooth : ∀ r : WithTop ℕ∞, ContDiff ℝ r A.f
  best : ∃ z, A.f z = 0 ∧ ∀ y, y ≠ z → 0 < A.f y
  unbounded : Tendsto (fun k => ‖A.x k‖) atTop atTop
  norm : ∀ k, ‖A.grad k‖ = 2
  gap : ∀ k, 9/4 < A.f (A.x k)
  step : ∀ k, A.t k = 1/2
  negative : ∀ k, A.dir k = -A.grad k
  strict : ∀ k (t : ℝ), t ≠ A.t k → A.f (A.x (k+1)) < A.f (A.x k + t • A.dir k)

theorem steep_exists : ∃ A : Search, Steep A := by
  obtain ⟨f,z,x,hs,hz,hbest,hu,h⟩ :=
    LineSearch.EscapingGradient.exists_escaping_steepest_descent
  let A : Search := {
    f := f
    x := x
    grad := fun k => gradient f (x k)
    dir := fun k => -gradient f (x k)
    t := fun _ => 1/2
    actual := fun _ => rfl
    descent := fun k => by rw [inner_neg_right, real_inner_self_eq_norm_sq, (h k).1]; norm_num
    pos := fun _ => by norm_num
    next := fun k => (h k).2.2.1
    exact_min := fun k t _ => by
      rcases eq_or_ne t (1/2) with ht | ht
      · rw [ht, (h k).2.2.1]
      exact ((h k).2.2.2.2 t ht).le
  }
  exact ⟨A, hs, ⟨z, hz, hbest⟩, hu, fun k => (h k).1, fun k => (h k).2.1,
    fun _ => rfl, fun _ => rfl, fun k => (h k).2.2.2.2⟩

namespace Steep

variable {A : Search}

lemma residual_norm (hs : Steep A) (k : ℕ) :
    ‖A.run.sourceStationarityResidualAt k‖ = 2 := by
  simp [A.residual, hs.norm]

lemma lower_limit (hs : Steep A) :
    liminf (fun k => ‖A.run.sourceStationarityResidualAt k‖) atTop = 2 := by
  simp_rw [hs.residual_norm]
  exact (tendsto_const_nhds (x := (2 : ℝ)) (f := (atTop : Filter ℕ))).liminf_eq

lemma not_bot (hs : Steep A) :
    ¬ Tendsto (fun k => A.run.objective (A.run.iterate k)) atTop atBot := by
  intro h
  obtain ⟨k, hk⟩ := (h.eventually (eventually_lt_atBot (9/4 : ℝ))).exists
  exact (hs.gap k).not_ge hk.le

end Steep

end VariableEliminationMethod.Escape
