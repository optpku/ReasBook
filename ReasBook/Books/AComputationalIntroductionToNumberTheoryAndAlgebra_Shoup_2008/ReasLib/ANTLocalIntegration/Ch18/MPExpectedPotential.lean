/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPTailCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Assemble

@[expose] public section
namespace ANTLocal.Ch18.MPProcess
open ANTLocal.Ch20.Proposal.RejectionLoop ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.EDFAccounting
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}

noncomputable def active (x : State F) : ℝ≥0∞ := if x.stopped then 0 else 1
noncomputable def remaining (book : ℕ → Fin ell → F) (x : State F) : ℝ≥0∞ :=
  ∑' n : ℕ, mean (runPrefix (step book) n x) active

theorem mean_sum {A I : Type*} (p : PMF A) (f : I → A → ℝ≥0∞) :
    mean p (fun a => ∑' i, f i a) = ∑' i, mean p (f i) := by
  unfold mean
  simp only [ENNReal.tsum_mul_left.symm]
  exact ENNReal.tsum_comm

theorem mean_scale {A : Type*} (p : PMF A) (c : ℝ≥0∞) (f : A → ℝ≥0∞) :
    mean p (fun a => c*f a) = c*mean p f := by
  unfold mean
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext a
  dsimp only
  ac_rfl

/-- The remaining expected number of source iterations satisfies the exact
Markov recurrence, including states from which the expectation is infinite. -/
theorem remaining_step (book : ℕ → Fin ell → F) (x : State F) :
    remaining book x = active x + mean (step book x) (remaining book) := by
  unfold remaining
  rw [tsum_eq_zero_add' ENNReal.summable,prefix_zero,mean_pure,mean_sum]
  congr 1
  apply tsum_congr
  intro n
  rw [show n+1=1+n by omega,prefix_add,prefix_succ,prefix_zero,PMF.pure_bind,mean_bind]

theorem remaining_initial (book : ℕ → Fin ell → F) :
    remaining book ⟨1,false⟩ = expectedIterations book := by
  have runEq (n : ℕ) : runPrefix (step book) n ⟨1,false⟩ = run book n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [prefix_succ,ih,run]
  unfold remaining expectedIterations
  apply tsum_congr
  intro n
  rw [runEq]
  unfold mean tailProbability active
  apply tsum_congr
  intro x
  cases h : x.stopped <;> simp [h]

theorem remaining_initial_le_three (book : ℕ → Fin ell → F)
    (hn : sequenceMinpoly (F:=F) book ≠ 0)
    (ind : LinearIndependent F (fun i : Fin (sequenceMinpoly (F:=F) book).natDegree => book i.val)) :
    remaining book ⟨1,false⟩ ≤ 3 := by
  rw [remaining_initial]
  exact (expectation_bounds_actual book hn ind).2

/-- An actual completed machine round whose decoded transition has precisely
the source law inherits the source's remaining-iteration potential. -/
theorem source_round_drift {S : Type*} {machine : S → PMF S}
    (T : RoundTrace machine) (book : ℕ → Fin ell → F)
    (decode : S → State F) (cost : S → ℝ≥0∞) (B : ℝ≥0∞)
    (live : ∀ s, T.Ready s → ¬ T.Done s → (decode s).stopped=false)
    (law : ∀ s, T.Ready s → ¬ T.Done s →
      (T.draw s).map (fun a => decode (T.next s a)) = step book (decode s))
    (charge : ∀ s, T.Ready s → ¬ T.Done s → ∀ a ∈ (T.draw s).support,
      cost (T.next s a) ≤ cost s+B)
    (s : S) (ready : T.Ready s) (running : ¬ T.Done s) :
    mean (T.draw s) (fun a => cost (T.next s a)+ B*remaining book (decode (T.next s a))) ≤
      cost s+B*remaining book (decode s) := by
  have recurrence :=  remaining_step book (decode s)
  rw [active,live s ready running] at recurrence
  simp only [Bool.false_eq_true, ↓reduceIte] at recurrence
  calc
    _ ≤ mean (T.draw s) (fun a => (cost s+B)+B*remaining book (decode (T.next s a))) :=
      mean_mono_support _ fun a ha => add_le_add (charge s ready running a ha) le_rfl
    _ = (cost s+B)+B*mean (step book (decode s)) (remaining book) := by
      rw [mean_add,mean_const,mean_scale,← mean_map,law s ready running]
    _ = cost s+B*remaining book (decode s) := by rw [recurrence,mul_add,mul_one,add_assoc]

end ANTLocal.Ch18.MPProcess
end

@[expose] public section
namespace ANTLocal.Ch18.MPProcess
open ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal.RejectionLoop ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.EDFAccounting
open scoped ENNReal

/-- A physical tape implementing the source MP transitions is Las Vegas,
with at most three charged rounds in expectation. This theorem also checks
all intermediate spaces through the round trace, and counts uniform draws. -/
theorem source_machine_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (book : ℕ → Fin ell → F) (hn : sequenceMinpoly (F:=F) book ≠ 0)
    (ind : LinearIndependent F (fun i : Fin (sequenceMinpoly (F:=F) book).natDegree => book i.val))
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (T : RoundTrace (countedRandomStep (F:=F) code))
    (decode : FieldRAM.State F × ℕ → State F)
    (done : ∀ z, T.Done z ↔ z.1.status=.done)
    (live : ∀ z, T.Ready z → ¬ T.Done z → (decode z).stopped=false)
    (law : ∀ z, T.Ready z → ¬ T.Done z →
      (T.draw z).map (fun a => decode (T.next z a)) = step book (decode z))
    (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code input entry = PMF.pure s)
    (initial : decode s=⟨1,false⟩) (B : ℕ)
    (charge : ∀ z, T.Ready z → ¬ T.Done z → ∀ a ∈ (T.draw z).support,
      countedCost (T.next z a) ≤ countedCost z+(B:ℝ≥0∞))
    (finiteWords : ∀ z, T.Ready z → ¬ T.Done z → (T.draw z).support.Finite)
    (positive : ∀ z, T.Ready z → ¬ T.Done z → ∀ a ∈ (T.draw z).support,
      countedCost z+1 ≤ countedCost (T.next z a))
    (spec : FieldRAM.Output F → Prop) (space : ℕ)
    (checkpoint : ∀ z, T.Ready z → z.1.fieldSpace ≤ input.fields.length+space ∧
      (T.Done z → spec (FieldRAM.readOutput z.1))) :
    CountedRandomFieldRAM.LasVegasWithin code input spec
      (countedCost s+3*(B:ℝ≥0∞)) space := by
  let potential := fun z => (B:ℝ≥0∞)*remaining book (decode z)
  have drift := source_round_drift T book decode countedCost (B:ℝ≥0∞) live law charge
  have budget : countedCost s+potential s ≤ countedCost s+3*(B:ℝ≥0∞) := by
    apply add_le_add le_rfl
    dsimp [potential]
    rw [initial,mul_comm 3]
    exact mul_le_mul_left' (remaining_initial_le_three book hn ind) _
  have progress : RoundProgress T countedCost := ⟨finiteWords,fun z hz hrun a ha _ => positive z hz hrun a ha⟩
  apply counted_lasVegas_of_rounds code input T done entry s ready enter spec
    (countedCost s+3*(B:ℝ≥0∞)) (by
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.natCast_ne_top _, ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)⟩) space checkpoint potential drift budget
    countedCost progress 0
  intro z _
  simp

end ANTLocal.Ch18.MPProcess
end
