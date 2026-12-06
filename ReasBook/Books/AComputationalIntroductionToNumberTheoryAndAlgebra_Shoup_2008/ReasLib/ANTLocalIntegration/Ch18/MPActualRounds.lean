/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPExpectedPotential
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Rounds

@[expose] public section
namespace ANTLocal.Ch18.MPProcess
open ANTLocal.Computation ANTLocal.Ch19 ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Proposal
open ANTLocal.Ch20.Proposal.RejectionLoop ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.EDFAccounting
open scoped ENNReal
universe u
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}

/-- The exact physical implementation of one source MP iteration. Each word
has its own finite arithmetic suffix; no uniform tail-time assumption is needed. -/
structure ActualRound (book : ℕ → Fin ell → F) (code : Program)
    (Ready : FieldRAM.State F × ℕ → Prop) (decode : FieldRAM.State F × ℕ → MPProcess.State F)
    (B : ℕ) (s : FieldRAM.State F × ℕ) where
  sampleTicks : ℕ
  atSample : (Fin ell → F) → FieldRAM.State F × ℕ
  tailTicks : (Fin ell → F) → ℕ
  next : (Fin ell → F) → FieldRAM.State F × ℕ
  positive : 0 < sampleTicks
  sampleLaw : continueCountedKernel code sampleTicks s = (PMF.uniformOfFintype (Fin ell → F)).map atSample
  tailLaw : ∀ a, continueCountedKernel code (tailTicks a) (atSample a)=PMF.pure (next a)
  nextReady : ∀ a, Ready (next a)
  live : (decode s).stopped=false
  sourceLaw : (PMF.uniformOfFintype (Fin ell → F)).map (fun a => decode (next a)) = step book (decode s)
  charge : ∀ a, countedCost (next a) ≤ countedCost s+(B:ℝ≥0∞)
  progress : ∀ a, countedCost s+1 ≤ countedCost (next a)

/-- Turn a source-faithful actual round into the shared physical round
certificate. The potential is the exact remaining source expectation. -/
noncomputable def ActualRound.edf {book : ℕ → Fin ell → F} {code : Program}
    {Ready : FieldRAM.State F × ℕ → Prop} {decode : FieldRAM.State F × ℕ → MPProcess.State F}
    {B : ℕ} {s : FieldRAM.State F × ℕ} (r : ActualRound book code Ready decode B s) :
    EDFRound code Ready (fun x => (B:ℝ≥0∞)*remaining book (decode x)) countedCost s := by
  classical
  refine ⟨Fin ell → F,PMF.uniformOfFintype _,Set.toFinite _,r.sampleTicks,r.atSample,
    r.tailTicks,r.next,r.positive,r.sampleLaw,(fun a _ => r.tailLaw a),
    (fun a _ => r.nextReady a),(fun a _ _ => r.progress a),?_⟩
  have recurrence:=remaining_step book (decode s)
  rw [active,r.live] at recurrence
  simp only [Bool.false_eq_true,↓reduceIte] at recurrence
  calc
    _ ≤ mean (PMF.uniformOfFintype (Fin ell → F))
        (fun a => (countedCost s+(B:ℝ≥0∞))+(B:ℝ≥0∞)*remaining book (decode (r.next a))) :=
      mean_mono_support _ fun a _ => add_le_add (r.charge a) le_rfl
    _ = (countedCost s+(B:ℝ≥0∞))+(B:ℝ≥0∞)*mean (step book (decode s)) (remaining book) := by
      rw [mean_add,mean_const,mean_scale,←mean_map,r.sourceLaw]
    _ = countedCost s+(B:ℝ≥0∞)*remaining book (decode s) := by
      rw [recurrence,mul_add,mul_one,add_assoc]

/-- A source-faithful physical iteration contract closes both charged and
ordinary cost statements, almost-sure termination, output and workspace. -/
theorem actual_rounds_bound (book : ℕ → Fin ell → F)
    (hn : sequenceMinpoly (F:=F) book ≠ 0)
    (ind : LinearIndependent F (fun i : Fin (sequenceMinpoly (F:=F) book).natDegree => book i.val))
    (code : Program) (input : FieldRAM.Input F) (Ready : FieldRAM.State F × ℕ → Prop)
    (decode : FieldRAM.State F × ℕ → MPProcess.State F) (B : ℕ)
    (certify : ∀ s, Ready s → s.1.status ≠ .done → Nonempty (ActualRound book code Ready decode B s))
    (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : Ready s)
    (enter : countedRandomRun code input entry=PMF.pure s) (initial : decode s=⟨1,false⟩)
    (spec : FieldRAM.Output F → Prop) (space : ℕ)
    (checkpoint : ∀ z, Ready z → z.1.fieldSpace ≤ input.fields.length+space ∧
      (z.1.status=.done → spec (FieldRAM.readOutput z.1))) :
    CountedRandomFieldRAM.LasVegasWithin code input spec (countedCost s+3*(B:ℝ≥0∞)) space := by
  classical
  let energy:=fun z => (B:ℝ≥0∞)*remaining book (decode z)
  have rounds (z : FieldRAM.State F × ℕ) (ready : Ready z) (live : z.1.status ≠ .done) :
      Nonempty (EDFRound code Ready energy countedCost z) :=
    ⟨(Classical.choice (certify z ready live)).edf⟩
  obtain ⟨T,tr,done,progress,drift⟩ := makeRounds code Ready energy countedCost rounds
  have checked (z : FieldRAM.State F × ℕ) (hz : T.Ready z) :
      z.1.fieldSpace ≤ input.fields.length+space ∧ (T.Done z → spec (FieldRAM.readOutput z.1)) := by
    rw [tr] at hz
    exact ⟨(checkpoint z hz).1,fun h => (checkpoint z hz).2 ((done z).mp h)⟩
  have budget : countedCost s+energy s ≤ countedCost s+3*(B:ℝ≥0∞) := by
    apply add_le_add le_rfl
    dsimp [energy]
    rw [initial,mul_comm 3]
    exact mul_le_mul_right (remaining_initial_le_three book hn ind) _
  have finite : countedCost s+3*(B:ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.natCast_ne_top _,ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)⟩
  apply counted_lasVegas_of_rounds code input T done entry s (by rw [tr];exact ready) enter spec
    (countedCost s+3*(B:ℝ≥0∞)) finite space checked energy drift budget countedCost progress 0
  intro z _
  simp

end ANTLocal.Ch18.MPProcess
end
