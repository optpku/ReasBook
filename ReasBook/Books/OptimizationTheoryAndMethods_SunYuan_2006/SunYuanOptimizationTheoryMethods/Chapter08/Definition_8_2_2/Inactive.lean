/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_2

/-! # Local feasibility of inactive inequalities -/

open Filter Topology

namespace ConstrainedOptimizationProblem

variable {n m : ℕ} {E I : Set (Fin m)}

local notation "Point" => Fin n → ℝ

/-- Only the sign of an inactive inequality near the base point matters in
the tangent cone calculation. Its derivative need not exist. -/
def InactiveFeasibleNear (p : ConstrainedOptimizationProblem n m E I) (x : Point) : Prop :=
  ∀ᶠ z in 𝓝 x, ∀ i ∈ p.ineqIndices, i ∉ p.activeConstraintIndexSet x → 0 ≤ p.constraint i z

theorem inactiveFeasibleNear_of_continuousAt
    (p : ConstrainedOptimizationProblem n m E I) (x : Point) (hx : x ∈ p)
    (h : ∀ i ∈ p.ineqIndices, i ∉ p.activeConstraintIndexSet x →
      ContinuousAt (p.constraint i) x) :
    p.InactiveFeasibleNear x := by
  rw [InactiveFeasibleNear, eventually_all]
  intro i
  by_cases hi : i ∈ p.ineqIndices ∧ i ∉ p.activeConstraintIndexSet x
  · have hp : 0 < p.constraint i x :=
      ((p.not_mem_activeConstraintIndexSet_iff hx i).mp hi.2).2
    filter_upwards [(h i hi.1 hi.2) (lt_mem_nhds hp)] with z hz
    exact fun _ _ => le_of_lt hz
  · exact Eventually.of_forall fun _ h₁ h₂ => (hi ⟨h₁, h₂⟩).elim

theorem inactiveFeasibleNear_of_gradients
    (p : ConstrainedOptimizationProblem n m E I) (x : Point) (hx : x ∈ p)
    (h : p.HasConstraintGradientsAt x) : p.InactiveFeasibleNear x :=
  p.inactiveFeasibleNear_of_continuousAt x hx fun i _ _ => (h i).continuousAt

theorem InactiveFeasibleNear.on_closedBall
    {p : ConstrainedOptimizationProblem n m E I} {x : Point} (h : p.InactiveFeasibleNear x) :
    ∃ δ > 0, ∀ ⦃z⦄, z ∈ Metric.closedBall x δ →
      ∀ ⦃i⦄, i ∈ p.ineqIndices → i ∉ p.activeConstraintIndexSet x → 0 ≤ p.constraint i z := by
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨δ, hδ, fun _ hz i => hb hz i⟩

theorem InactiveFeasibleNear.on_segment
    {p : ConstrainedOptimizationProblem n m E I} {x : Point} (h : p.InactiveFeasibleNear x)
    (d : Point) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ,
      ∀ i ∈ p.ineqIndices, i ∉ p.activeConstraintIndexSet x → 0 ≤ p.constraint i (x + t • d) := by
  have ht : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • d) := by fun_prop
    simpa using hc.tendsto 0
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ht.eventually h)
  refine ⟨δ, hδ, fun t hmem => hb ?_⟩
  simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg hmem.1] using hmem.2

end ConstrainedOptimizationProblem
