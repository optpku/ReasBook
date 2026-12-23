/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_1_4

open scoped ConstrainedArgmin

noncomputable section

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Nesterov, *Lectures on Convex Optimization*, Definition 4.1.1, p. 252,
equation (4.1.25). The inequality holds about **every** minimizer. -/
class StarConvexFunction (f : E → ℝ) : Prop where
  /-- The set of minimizers is nonempty. -/
  nonempty : (argmin[Set.univ] f).Nonempty
  /-- Every minimizer serves as a center for the segment inequality. -/
  starCenter_of_mem : ∀ {y : E}, y ∈ argmin[Set.univ] f →
    StarConvexWithRespectToOn f y Set.univ

/-- Extract a single center when the proof needs no particular choice. -/
theorem StarConvexFunction.exists_starCenter
    {f : E → ℝ} (hf : StarConvexFunction f) :
    ∃ y, y ∈ argmin[Set.univ] f ∧ StarConvexWithRespectToOn f y Set.univ := by
  obtain ⟨y, hy⟩ := hf.nonempty
  exact ⟨y, hy, hf.starCenter_of_mem hy⟩

/-- One minimizer witnesses nonemptiness. The segment condition must hold
at all minimizers, including those closest to a given iterate. -/
theorem starConvexFunction_of_mem_argmin
    {f : E → ℝ} {xStar : E}
    (hxStar : xStar ∈ argmin[Set.univ] f)
    (hstar : ∀ {y : E}, y ∈ argmin[Set.univ] f →
      StarConvexWithRespectToOn f y Set.univ) :
    StarConvexFunction f :=
  ⟨⟨xStar, hxStar⟩, hstar⟩

/-- The same criterion in the language of global minima. -/
theorem starConvexFunction_of_isMinOn
    {f : E → ℝ} {xStar : E}
    (hxStar : IsMinOn f Set.univ xStar)
    (hstar : ∀ {y : E}, IsMinOn f Set.univ y →
      StarConvexWithRespectToOn f y Set.univ) :
    StarConvexFunction f := by
  refine ⟨⟨xStar, mem_constrainedArgmin_iff.mpr ⟨Set.mem_univ _, hxStar⟩⟩, ?_⟩
  intro y hy
  exact hstar (mem_constrainedArgmin_iff.mp hy).2

/-- With a unique optimum it suffices to check the inequality at that point. -/
theorem starConvexFunction_of_unique_minimizer
    {f : E → ℝ} {xStar : E}
    (hxStar : xStar ∈ argmin[Set.univ] f)
    (hunique : ∀ y ∈ argmin[Set.univ] f, y = xStar)
    (hstar : StarConvexWithRespectToOn f xStar Set.univ) :
    StarConvexFunction f := by
  refine starConvexFunction_of_mem_argmin hxStar ?_
  intro y hy
  rw [hunique y hy]
  exact hstar

/-- A star-convex function admits a global minimizer serving as a star center. -/
theorem StarConvexFunction.exists_starCenter_isMinOn
    {f : E → ℝ} (hf : StarConvexFunction f) :
    ∃ xStar, IsMinOn f Set.univ xStar ∧
      StarConvexWithRespectToOn f xStar Set.univ :=
by
  rcases hf.exists_starCenter with ⟨xStar, hxStar, hstar⟩
  rw [mem_constrainedArgmin_iff] at hxStar
  exact ⟨xStar, hxStar.2, hstar⟩

/-- The global minimizer set of a star-convex function is nonempty. -/
theorem StarConvexFunction.argmin_nonempty
    {f : E → ℝ} (hf : StarConvexFunction f) :
    (argmin[Set.univ] f).Nonempty := by
  rcases hf.exists_starCenter with ⟨xStar, hxStar, -⟩
  exact ⟨xStar, hxStar⟩

/-- Constant real-valued functions are star-convex. -/
instance starConvexFunction_const [Nonempty E] (c : ℝ) :
    StarConvexFunction (fun _ : E ↦ c) := by
  rcases ‹Nonempty E› with ⟨xStar⟩
  refine ⟨⟨xStar, ?_⟩, ?_⟩
  · simp [isMinOn_univ_iff]
  · intro y _
    constructor
    · simp
    · intro x hx α hα
      have hconst : (1 - α) * c + α * c = c := by ring
      simp [hconst]
