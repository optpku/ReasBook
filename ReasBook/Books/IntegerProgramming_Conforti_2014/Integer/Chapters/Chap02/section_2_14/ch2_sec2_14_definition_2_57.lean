/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_57.SingleMachineReleaseTime

/-!
Single-machine scheduling with release times.

Definition 2.57 is formalized by the reusable owner `SingleMachineReleaseTimeProblem`, together
with the directed off-diagonal ordering-variable carrier
`SingleMachineReleaseTimeProblem.jobArc`, the source-facing feasibility/objective/objective-values
API, and the canonical bridge
`SingleMachineReleaseTimeProblem.toMixedIntegerLinearProgram` to the Chapter 1
`MixedIntegerLinearProgram`.
-/

/- Definition 2.57 [Single-machine scheduling with release times: ILP]: the textbook formulation
with release times `r`, processing times `p`, weights `w`, start times `s`, completion times `C`,
binary ordering variables `δ`, and big-M parameter `M` is formalized by the declarations below. -/
#check SingleMachineReleaseTimeProblem
#check SingleMachineReleaseTimeProblem.jobArc
#check SingleMachineReleaseTimeProblem.jobArcOfNe
#check SingleMachineReleaseTimeProblem.reverseJobArc
#check SingleMachineReleaseTimeProblem.reverseJobArc_reverseJobArc
#check SingleMachineReleaseTimeProblem.ofData
#check SingleMachineReleaseTimeProblem.feasible
#check SingleMachineReleaseTimeProblem.feasible_iff
#check SingleMachineReleaseTimeProblem.feasible_releaseTime
#check SingleMachineReleaseTimeProblem.feasible_completionTime
#check SingleMachineReleaseTimeProblem.feasible_nonoverlapForward
#check SingleMachineReleaseTimeProblem.feasible_nonoverlapBackward
#check SingleMachineReleaseTimeProblem.feasible_pairwiseChoice
#check SingleMachineReleaseTimeProblem.feasible_start_nonneg
#check SingleMachineReleaseTimeProblem.feasible_completion_nonneg
#check SingleMachineReleaseTimeProblem.feasible_binary
#check SingleMachineReleaseTimeProblem.objectiveValue
#check SingleMachineReleaseTimeProblem.objectiveValue_def
#check SingleMachineReleaseTimeProblem.objectiveValues
#check SingleMachineReleaseTimeProblem.mem_objectiveValues_iff
#check SingleMachineReleaseTimeProblem.toMixedIntegerLinearProgram
#check SingleMachineReleaseTimeProblem.toMixedIntegerLinearProgram_isMixedZeroOne
#check
  SingleMachineReleaseTimeProblem.objectiveValues_eq_toMixedIntegerLinearProgram_objectiveValues

namespace SingleMachineReleaseTimeProblem

variable {n : ℕ} (P : SingleMachineReleaseTimeProblem n)

/-- Nonpreemptive single-machine schedules, without an artificial horizon. -/
def schedule (s : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ s i ∧ P.releaseTime i ≤ s i) ∧
  ∀ i j, i ≠ j → s i + P.processingTime i ≤ s j ∨ s j + P.processingTime j ≤ s i

noncomputable def releaseBound := ∑ i, max (P.releaseTime i) 0

/-- Replace the caller's M by a bound computed from the data. -/
noncomputable def boundedModel : SingleMachineReleaseTimeProblem n :=
  {P with bigM := P.releaseBound + ∑ i, P.processingTime i}

/-- Remove excessive idle time without changing the order or delaying any job. -/
theorem compress {s : Fin n → ℝ} (hs : P.schedule s) :
    ∃ u, P.schedule u ∧ (∀ i, u i ≤ s i) ∧
      ∀ i, u i + P.processingTime i ≤ P.boundedModel.bigM := by
  classical
  let B (i : Fin n) := Finset.univ.filter fun j => s j < s i
  let t (i : Fin n) := P.releaseBound + (B i).sum P.processingTime
  let u (i : Fin n) := min (s i) (t i)
  have notmem (i : Fin n) : i ∉ B i := by simp [B]
  have finish (i : Fin n) (S : Finset (Fin n)) (h : insert i (B i) ⊆ S) :
      u i + P.processingTime i ≤ P.releaseBound + S.sum P.processingTime := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg h
      (fun j _ _ => (P.processing_pos j).le)
    rw [Finset.sum_insert (notmem i)] at hsum
    have hmin : u i ≤ P.releaseBound + (B i).sum P.processingTime := min_le_right _ _
    linarith
  have before (i j : Fin n) (h : s i + P.processingTime i ≤ s j) :
      u i + P.processingTime i ≤ u j := by
    have hij : s i < s j := by linarith [P.processing_pos i]
    refine le_min (le_trans (add_le_add_left (min_le_left _ _) _) h) (finish i (B j) ?_)
    intro l hl
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hl ⊢
    rcases hl with rfl | hlt
    · exact hij
    · exact hlt.trans hij
  refine ⟨u, ⟨?_, ?_⟩, fun i => min_le_left _ _, fun i => finish i _ (Finset.subset_univ _)⟩
  · intro i
    have hr : max (P.releaseTime i) 0 ≤ P.releaseBound :=
      Finset.single_le_sum (f := fun j => max (P.releaseTime j) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i)
    have ht : P.releaseBound ≤ t i :=
      le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => (P.processing_pos j).le))
    exact ⟨le_min (hs.1 i).1 ((le_max_right _ _).trans (hr.trans ht)),
      le_min (hs.1 i).2 ((le_max_left _ _).trans (hr.trans ht))⟩
  · intro i j h
    exact (hs.2 i j h).imp (before i j) (before j i)

/-- A schedule within the horizon gives feasible ordering indicators. -/
theorem encode {s : Fin n → ℝ} (hs : P.schedule s)
    (ht : ∀ i, s i + P.processingTime i ≤ P.boundedModel.bigM) :
    ∃ δ, P.boundedModel.feasible s (fun i => s i + P.processingTime i) δ := by
  classical
  let δ (a : jobArc n) : ℝ := if s a.1.1 < s a.1.2 then 1 else 0
  have casesArc (a : jobArc n) :
      (δ a = 1 ∧ s a.1.1 + P.processingTime a.1.1 ≤ s a.1.2) ∨
      (δ a = 0 ∧ s a.1.2 + P.processingTime a.1.2 ≤ s a.1.1) := by
    rcases hs.2 _ _ a.2 with h | h
    · exact Or.inl ⟨if_pos (by linarith [P.processing_pos a.1.1]), h⟩
    · exact Or.inr ⟨if_neg (by linarith [P.processing_pos a.1.2]), h⟩
  refine ⟨δ, fun i => (hs.1 i).2, fun _ => rfl, ?_, ?_, ?_, fun i => (hs.1 i).1,
    fun i => add_nonneg (hs.1 i).1 (P.processing_pos i).le, ?_⟩
  · intro a
    dsimp [jobArcHead, jobArcTail]
    rcases casesArc a with ⟨he,h⟩ | ⟨he,h⟩
    · simpa [he] using h
    · rw [he]; linarith [ht a.1.1, (hs.1 a.1.2).1]
  · intro a
    dsimp [jobArcHead, jobArcTail]
    rcases casesArc a with ⟨he,h⟩ | ⟨he,h⟩
    · rw [he]; linarith [ht a.1.2, (hs.1 a.1.1).1]
    · simpa [he] using h
  · intro i j h
    rcases hs.2 i j h.ne with h' | h'
    · have hlt : s i < s j := by linarith [P.processing_pos i]
      simp [δ, jobArcOfNe, hlt, hlt.not_gt]
    · have hlt : s j < s i := by linarith [P.processing_pos j]
      simp [δ, jobArcOfNe, hlt, hlt.not_gt]
  · intro a
    exact (casesArc a).symm.imp And.left And.left

theorem decode {s C : Fin n → ℝ} {δ : jobArc n → ℝ} (h : P.feasible s C δ) :
    P.schedule s := by
  refine ⟨fun i => ⟨feasible_start_nonneg h i, feasible_releaseTime h i⟩, ?_⟩
  intro i j hij
  let a := jobArcOfNe i j hij
  rcases feasible_binary h a with hz | ho
  · right
    have hu := feasible_nonoverlapBackward h a
    rw [hz, mul_zero, sub_zero] at hu
    exact (feasible_completionTime h j).symm.le.trans hu
  · left
    have hu := feasible_nonoverlapForward h a
    rw [ho, sub_self, mul_zero, sub_zero] at hu
    exact (feasible_completionTime h i).symm.le.trans hu

/-- Exercise 2.17. For every cost budget, the original scheduling problem
and the Chapter 1 mixed-binary program meet it simultaneously. -/
theorem exercise_2_17 (b : ℝ) :
    (∃ s, P.schedule s ∧ P.objectiveValue (fun i => s i + P.processingTime i) ≤ b) ↔
    ∃ r ∈ P.boundedModel.toMixedIntegerLinearProgram.objectiveValues, r ≤ b := by
  rw [← objectiveValues_eq_toMixedIntegerLinearProgram_objectiveValues]
  constructor
  · rintro ⟨s,hs,hb⟩
    obtain ⟨u,hu,hle,hend⟩ := P.compress hs
    obtain ⟨δ,hδ⟩ := P.encode hu hend
    refine ⟨_, ⟨u,_,δ,hδ,rfl⟩, le_trans ?_ hb⟩
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (add_le_add_left (hle i) _) (P.weight_nonneg i)
  · rintro ⟨_,⟨s,C,δ,h,rfl⟩,hb⟩
    refine ⟨s, P.boundedModel.decode h, ?_⟩
    have he : C = fun i => s i + P.processingTime i := funext (feasible_completionTime (P := P.boundedModel) h)
    subst C
    exact hb

/-- M=0 is an error in the unrestricted parameterization, even for two
unit jobs which can run consecutively. -/
theorem exercise_2_17_zero_M :
    ∃ P : SingleMachineReleaseTimeProblem 2, P.bigM = 0 ∧
      (∃ s, P.schedule s) ∧ P.objectiveValues = ∅ := by
  let P : SingleMachineReleaseTimeProblem 2 :=
    ⟨fun _ => 0, fun _ => 1, fun _ => 1, 0, fun _ => zero_lt_one, fun _ => zero_le_one⟩
  refine ⟨P,rfl,⟨fun i => (i.val : ℝ), ?_, ?_⟩, Set.eq_empty_of_forall_notMem ?_⟩
  · intro i; simp [P]
  · intro i j hij
    dsimp [P]
    rcases lt_or_gt_of_ne hij with h | h
    · left; exact_mod_cast (show i.val + 1 ≤ j.val from h)
    · right; exact_mod_cast (show j.val + 1 ≤ i.val from h)
  · rintro _ ⟨s,C,δ,h,_⟩
    let a := jobArcOfNe (0 : Fin 2) 1 (by decide)
    have h1 := feasible_nonoverlapForward h a
    have h2 := feasible_nonoverlapBackward h a
    simp [a, P, jobArcHead, jobArcTail, jobArcOfNe] at h1 h2
    have h3 := feasible_completionTime h 0
    have h4 := feasible_completionTime h 1
    dsimp [P] at h3 h4
    linarith

end SingleMachineReleaseTimeProblem
