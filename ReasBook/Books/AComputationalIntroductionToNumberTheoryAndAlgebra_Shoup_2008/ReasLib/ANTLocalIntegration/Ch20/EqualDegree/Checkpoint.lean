/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Width
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.RandomLift
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Rounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.AgendaBudget
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Leaf

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RejectionLoop ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.EDFAccounting
open ANTLocal.Ch20.EqualDegreeOutput
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F]

abbrev blockWidth (f : F[X]) := f.natDegree+1
abbrev fieldCard (F : Type*) [Fintype F] := Fintype.card F
abbrev fieldWidth (F : Type*) [Fintype F] := Nat.size (fieldCard F)-1

def layoutBudget (f : F[X]) : ℕ := 128*(blockWidth f)^2

def energyRate (k : ℕ) (F : Type*) [Fintype F] : ℝ≥0∞ :=
  ((64*k*Nat.size (fieldCard F) : ℕ) : ℝ≥0∞)

structure Checkpoint (f : F[X]) (k : ℕ) (s : State F) (finished todo : List F[X]) : Prop where
  pc : s.pc=27
  live : s.status=.running
  controls : AgendaControls s (blockWidth f) k (fieldCard F) finished.length (finished++todo).length
  pool : FactorPool s (blockWidth f) (finished++todo)
  agenda : FactorAgenda f k finished todo
  gap : GapZero s (blockWidth f)
  fieldWidth : s.naturals binaryWidthReg=EDFMachine.fieldWidth F
  memory : FiniteMemory s
  space : s.fieldSpace≤layoutBudget f

def IsLive (f : F[X]) (k : ℕ) (s : State F) : Prop :=
  ∃ finished todo, Checkpoint f k s finished todo

def EDFReady (f : F[X]) (k : ℕ) (z : State F × ℕ) : Prop :=
  (z.1.status=.done ∧ z.1.fieldSpace≤layoutBudget f ∧ factorSpec f k (FieldRAM.readOutput z.1)) ∨
    IsLive f k z.1

noncomputable def statePotential (f : F[X]) (k : ℕ) (s : State F) : ℕ := by
  classical
  exact if live : IsLive f k s then potential (Classical.choose (Classical.choose_spec live)) else 0

theorem statePotential_live {f : F[X]} {k : ℕ} {s : State F} {done todo : List F[X]}
    (h : Checkpoint f k s done todo) : statePotential f k s=potential todo := by
  classical
  have live : IsLive f k s := ⟨done,todo,h⟩
  rw [statePotential,dif_pos live]
  have other := Classical.choose_spec (Classical.choose_spec live)
  have sameDone := h.controls.done.symm.trans other.controls.done
  have sameTotal := h.controls.total.symm.trans other.controls.total
  obtain ⟨_,ht⟩ := FactorPool.agenda_unique h.pool other.pool sameDone sameTotal
  rw [ht]

theorem statePotential_done {f : F[X]} {k : ℕ} {s : State F} (h : s.status=.done) :
    statePotential f k s=0 := by
  classical
  rw [statePotential,dif_neg]
  rintro ⟨_,_,h'⟩
  exact FieldRAM.Status.noConfusion (h.symm.trans h'.live)

noncomputable def energy (f : F[X]) (k : ℕ) (z : State F × ℕ) : ℝ≥0∞ :=
  4 * energyRate k F * (statePotential f k z.1 : ℝ≥0∞)

noncomputable def watch (z : State F × ℕ) : ℝ≥0∞ :=
  if z.1.status=.done then 0 else countedCost z + (z.1.naturals doneReg : ℝ≥0∞)

theorem watch_bound (f : F[X]) (k : ℕ) {s : State F × ℕ} (h : EDFReady f k s) :
    watch s ≤ countedCost s + (f.natDegree : ℝ≥0∞) := by
  classical
  rcases h with hend | ⟨done,todo,live⟩
  · simp [watch,hend.1]
  · have le : done.length≤f.natDegree :=
      (Nat.le_add_right _ _).trans (by simpa using live.agenda.slotCount)
    have hNot : s.1.status≠.done := by rw [live.live]; decide
    rw [watch,if_neg hNot,live.controls.done]
    exact add_le_add le_rfl (show (done.length:ℝ≥0∞) ≤ (f.natDegree:ℝ≥0∞) by exact_mod_cast le)

theorem ready_correct {f : F[X]} {k : ℕ} {z : State F × ℕ} (h : EDFReady f k z) :
    z.1.fieldSpace≤layoutBudget f ∧ (z.1.status=.done → factorSpec f k (FieldRAM.readOutput z.1)) := by
  rcases h with ⟨_,fit,valid⟩ | ⟨_,_,live⟩
  · exact ⟨fit,fun _ => valid⟩
  · exact ⟨live.space,fun stop => False.elim (FieldRAM.Status.noConfusion (stop.symm.trans live.live))⟩

theorem space_at_most {f : F[X]} {k : ℕ} {done todo : List F[X]}
    (a : FactorAgenda f k done todo) :
    (128+(done++todo).length)*blockWidth f ≤ layoutBudget f := by
  have h := a.slotCount
  rw [layoutBudget,pow_two,←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  dsimp only [blockWidth]
  omega

theorem space_reserve {f : F[X]} : 80*blockWidth f ≤ layoutBudget f := by
  rw [layoutBudget,pow_two,←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  dsimp only [blockWidth]
  omega

theorem finite_after_path {s z : State F} {P : Program} {t : ℕ}
    (path : DetPath P s z t) (finite : FiniteMemory s) : FiniteMemory z := by
  induction path with
  | nil => exact finite
  | cons fetch tick rest ih =>
    apply ih
    rw [←tick]
    exact finite.step _

theorem detRound {P : Program} {f : F[X]} {k : ℕ} {s z : State F × ℕ} {ticks : ℕ}
    (positive : 0<ticks)
    (path : continueCountedKernel P ticks s=PMF.pure z)
    (next : EDFReady f k z)
    (increase : z.1.status≠.done → watch s+1≤watch z)
    (drift : countedCost z+energy f k z≤countedCost s+energy f k s) :
    Nonempty (EDFRound P (EDFReady f k) (energy f k) watch s) := by
  refine ⟨⟨PUnit,PMF.pure PUnit.unit,Set.toFinite _,ticks,fun _ => z,fun _ => 0,fun _ => z,
    positive,by simpa only [PMF.pure_map] using path,fun _ _ => rfl,fun _ _ => next,
    fun _ _ => increase,?_⟩⟩
  rw [mean_pure]
  exact drift

end ANTLocal.Ch20.EDFMachine
end
