/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_11
import SunYuanOptimizationTheoryMethods.Chapter08.Exercise_8_3

/-! # Inactive inequality in Theorem 8.2.11 and Exercise 8.3

The only inequality has strictly positive slack at zero and is violated
everywhere else. The active constraint family is empty at zero, so both
LICQ and the linearity hypothesis hold. The tangent cone is a singleton,
whereas the linearized feasible direction set is the whole line.
-/

open ConstrainedOptimizationProblem Filter Topology

noncomputable section
namespace IsolatedFeasiblePoint

abbrev X := Fin 1 → ℝ

open scoped Classical in
def problem : ConstrainedOptimizationProblem 1 1 ∅ Set.univ where
  objective _ := 0
  constraint _ x := if x = 0 then 1 else -1
  eqIndices_union_ineqIndices := by simp
  eqIndices_disjoint_ineqIndices := by simp

lemma mem (z : X) : z ∈ problem ↔ z = 0 := by
  rw [problem.mem_iff]
  by_cases h : z = 0 <;> simp [problem, h]

lemma active : problem.activeConstraintIndexSet 0 = ∅ := by
  ext i
  simp [activeConstraintIndexSet, activeIneqIndexSet, eqIndices, problem]

theorem licq : problem.LicqAt 0 := by
  constructor
  · intro i hi
    rw [active] at hi
    exact hi.elim
  · rw [active]
    exact linearIndepOn_empty _ _

theorem linear : ∀ i ∈ problem.activeConstraintIndexSet 0,
    ∃ ci : X →ₗ[ℝ] ℝ, problem.constraint i = ci := by
  simp [active]

lemma linearized (d : X) : d ∈ problem.linearizedFeasibleDirectionSet 0 := by
  apply (problem.mem_linearizedFeasibleDirectionSet_iff_explicit 0 d).mpr
  refine ⟨(mem 0).mpr rfl, licq.hasActiveConstraintGradientsAt, ?_, ?_⟩
  · simp [eqIndices, problem]
  · simp [activeIneqIndexSet, problem]

lemma zero_of_mem_tangent {d : X} (hd : d ∈ posTangentConeAt problem.feasibleSet 0) :
    d = 0 := by
  obtain ⟨v, t, ht, hm, hv, _⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hd
  have hz : v = fun _ => 0 := by
    ext k : 1
    have h := (mem _).mp (hm k)
    rw [zero_add, smul_eq_zero] at h
    exact h.resolve_left (ht k).ne'
  rw [hz] at hv
  exact tendsto_nhds_unique hv tendsto_const_nhds

theorem failure : ¬ problem.ConstraintQualificationAt 0 := by
  intro hc
  have hd := linearized 1
  rw [← (problem.constraintQualificationAt_iff 0).mp hc] at hd
  exact one_ne_zero (zero_of_mem_tangent hd)

end IsolatedFeasiblePoint

end
