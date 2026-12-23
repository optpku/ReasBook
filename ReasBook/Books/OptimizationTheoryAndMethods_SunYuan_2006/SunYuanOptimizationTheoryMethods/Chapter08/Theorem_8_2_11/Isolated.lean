/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_11

/-! # Pointwise differentiability alone in Theorem 8.2.11

There is a single equality constraint on the plane. Its derivative at the
origin is the second projection. The only feasible point is the origin.
This shows that LICQ and differentiability of every constraint at the point
alone do not suffice for the conclusion about the tangent cone. There are
no inactive inequalities in this example.
-/

open ConstrainedOptimizationProblem Filter Topology

noncomputable section
namespace IsolatedEquality

abbrev X := Fin 2 → ℝ

open scoped Classical in
def c (z : X) : ℝ := if z 1 = 0 then z 0 ^ 2 else z 1

def problem : ConstrainedOptimizationProblem 2 1 Set.univ ∅ where
  objective _ := 0
  constraint _ := c
  eqIndices_union_ineqIndices := by simp
  eqIndices_disjoint_ineqIndices := by simp

theorem deriv : HasFDerivAt c (ContinuousLinearMap.proj (R := ℝ) 1) (0 : X) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : X) hε] with x hx
  have hx' : ‖x‖ < ε := by simpa [Metric.mem_ball] using hx
  have hl : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
  by_cases h : x 1 = 0
  · simpa [c, h, sq, abs_mul] using
      mul_le_mul (hl.trans hx'.le) hl (abs_nonneg _) hε.le
  · simp [c, h, mul_nonneg hε.le (norm_nonneg x)]

theorem mem (x : X) : x ∈ problem ↔ x = 0 := by
  rw [problem.mem_iff]
  constructor
  · intro hm
    have hx : c x = 0 := hm.1 0 (Set.mem_univ _)
    by_cases h : x 1 = 0
    · have h₀ : x 0 = 0 := by simpa [c, h] using hx
      ext i
      fin_cases i <;> assumption
    · simp [c, h] at hx
  · rintro rfl
    simp [problem, c]

theorem gradients : problem.HasConstraintGradientsAt 0 := fun _ => deriv.differentiableAt

lemma pairing (d : X) (i : Fin 1) : problem.linearizedConstraintPairing 0 d i = d 1 := by
  change fderiv ℝ c 0 d = d 1
  rw [deriv.fderiv]
  rfl

theorem licq : problem.LicqAt 0 := by
  refine ⟨fun _ _ => deriv.differentiableAt, ?_⟩
  have ha : problem.activeConstraintIndexSet 0 = {0} := by
    ext i
    fin_cases i
    simp [activeConstraintIndexSet, eqIndices, problem]
  rw [ha, linearIndepOn_singleton_iff]
  intro h
  have he := problem.linearizedConstraintPairing_eq_euclideanConstraint 0 (1 : X) 0
  rw [pairing, ← inner_gradient_left, h, inner_zero_left] at he
  exact one_ne_zero he

theorem failure : ¬ problem.ConstraintQualificationAt 0 := by
  let d : X := ![1, 0]
  have hd : d ∈ problem.linearizedFeasibleDirectionSet 0 := by
    apply (problem.mem_linearizedFeasibleDirectionSet_iff_explicit 0 d).mpr
    refine ⟨(mem 0).mpr rfl, licq.hasActiveConstraintGradientsAt, ?_, ?_⟩
    · exact fun i _ => pairing d i
    · simp [problem, activeIneqIndexSet, ineqIndices]
  intro hc
  rw [← (problem.constraintQualificationAt_iff 0).mp hc] at hd
  obtain ⟨v, t, ht, hm, hv, _⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hd
  have hz : v = fun _ => 0 := by
    ext k : 1
    have h := (mem _).mp (hm k)
    rw [zero_add, smul_eq_zero] at h
    exact h.resolve_left (ht k).ne'
  rw [hz] at hv
  have he : d = 0 := tendsto_nhds_unique hv tendsto_const_nhds
  exact one_ne_zero (congrFun he 0)

end IsolatedEquality

end
