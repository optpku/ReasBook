/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_7_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_7_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_7_9

/-! # Strict feasible pairs in the three cone applications -/

namespace ConeExamples

theorem ones : ((1,1) : ℝ × ℝ) ∈ interior powerConeQ1 := by
  have ho : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  refine interior_maximal ?_ ho ⟨zero_lt_one, zero_lt_one⟩
  exact fun x hx => (mem_powerConeQ1_iff _ _).mpr ⟨hx.1.le,hx.2.le⟩

theorem power (α : ℝ) :
    ∃ x ∈ interior powerConeQ1, ∃ z : ℝ, (powerConeGeometricMean α x,z) ∈
      interior powerConeQ2 := by
  refine ⟨(1,1), ones, 0, ?_⟩
  have ho : IsOpen {p : ℝ × ℝ | |p.2| < p.1} :=
    isOpen_lt continuous_snd.abs continuous_fst
  refine interior_maximal ?_ ho ?_
  · exact fun p h => (mem_powerConeQ2_iff _ _).mpr h.le
  · simp [powerConeGeometricMean_apply, Real.one_rpow]

theorem powerPlus (α : ℝ) :
    ∃ x ∈ interior powerConeQ1, ∃ z : ℝ, (powerConeGeometricMean α x,z) ∈
      interior qTwoPlus := by
  refine ⟨(1,1), ones, 0, ?_⟩
  have ho : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
  refine interior_maximal ?_ ho ?_
  · exact fun p h => (mem_qTwoPlus_iff _ _).mpr h.le
  simp [powerConeGeometricMean_apply, Real.one_rpow]

theorem entropy :
    ∃ x ∈ interior powerConeQ1, ∃ z : ℝ, (entropyEpigraphRelativeEntropy x,z) ∈
      interior entropyEpigraphQ2 := by
  refine ⟨(1,1), ones, 1, ?_⟩
  have ho : IsOpen {p : ℝ × ℝ | 0 < p.1+p.2} :=
    isOpen_lt continuous_const (continuous_fst.add continuous_snd)
  refine interior_maximal ?_ ho ?_
  · exact fun p h => (mem_entropyEpigraphQ2_iff _ _).mpr h.le
  · simp [entropyEpigraphRelativeEntropy_apply]

end ConeExamples
