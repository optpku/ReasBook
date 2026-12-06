/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.AgendaCaller
import Mathlib.Tactic

/-! Reconnect the deterministic polynomial split to the mutable factor list.
The draw, the arithmetic, and the commit all belong to this same counted run. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Agenda
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput CantorZassenhaus CompactFactor
open Proposal Proposal.TrialAccounting Proposal.RejectionLoop EDFAccounting
open scoped ENNReal
variable {F : Type*} [Field F] [Fintype F]

structure SplitReturn [DecidableEq F] (f g h : F[X]) (k extra price : ℕ)
    (done tail : List F[X]) (s z : State F) : Prop where
  pc : z.pc = splitPC
  live : z.status = .running
  regs : ∀ i ∈ protectedRegs, z.naturals i = s.naturals i
  tags : ∀ j, z.naturals (tagAddress j) = s.naturals (tagAddress j)
  frame : ∀ j, (64*(f.natDegree+1) ≤ j ∧ j < 80*(f.natDegree+1)) ∨
    (B f ≤ j ∧ j < B f + extent (done ++ g::tail)) → z.fields j = s.fields j
  room : z.fieldSpace ≤ cap f + extra
  width : z.naturals currentWidthReg = g.natDegree+1
  degree : z.naturals 8 = h.natDegree
  monic : h.Monic
  cofactor : (g/h).Monic
  product : h*(g/h) = g
  first : ∀ i < h.natDegree, z.fields i = h.coeff i
  second : ∀ i < (g/h).natDegree, z.fields (10*g.natDegree+2+(h.natDegree+i)) = (g/h).coeff i
  charge : z.fieldOps + g.natDegree ≤ s.fieldOps + price*g.natDegree^2

def KernelReturns (P : Program) (odd : Bool) (extra price : ℕ) (f : F[X]) (k : ℕ) : Prop :=
  ∀ [DecidableEq F] (g : F[X]) (n : ℕ) (s : State F) (done tail : List F[X])
    (u : State F × ℕ) (a : Fin g.natDegree → F), Sampled f g k n s done tail u a extra →
    0 < k → k < g.natDegree →
    ∃ ticks z, continueCountedKernel P ticks u = PMF.pure (z,u.2) ∧
      SplitReturn f g (monicGCD (value odd g k a) g) k extra price done tail u.1 z

theorem trial_returns (P : Program) (sites : AgendaSites P) (odd : Bool) (extra price : ℕ)
    (f : F[X]) (k : ℕ) (kernel : KernelReturns P odd extra price f k) :
    TrialReturns P odd extra price f k := by
  intro _ g n s done tail u a sample hk large
  obtain ⟨t,mid,ran,out⟩ := kernel g n s done tail u a sample hk large
  have finite : FiniteMemory mid := by
    apply FiniteMemory.countedAdvance P t (p:=PMF.pure u) (z:=(mid,u.2))
    · intro z hz
      obtain rfl : z=u := by simpa using hz
      exact sample.resident.memory
    · rw [advance_pure_eq_continuation,ran]; simp
  have active := transport_stored sample.resident out.pc out.live out.regs out.tags out.frame finite out.room
  obtain ⟨m,z,tailRun,next,fee⟩ := next_agenda_at P sites extra f g _ _ k done tail mid active
    out.width out.degree out.monic out.cofactor out.product out.first out.second
  refine ⟨t+m,(z,u.2),?_,next,sample.draws,?_⟩
  · rw [continuation_add,ran,PMF.pure_bind]; exact tailRun.counted u.2
  · have cost := out.charge
    rw [sample.field] at cost
    have raw : totalFieldOperations (z,u.2) ≤ totalFieldOperations (s,n) + price*g.natDegree^2 := by
      simp only [totalFieldOperations,fee,sample.draws]; omega
    exact_mod_cast raw

def trialPrice (A d k q : ℕ) := A*(k.size*(d.sqrt+1)+q.size)
def trialSpace (A d : ℕ) := A*d*(d.sqrt+1)
def bandConstant (A : ℕ) := 322+6*A

theorem band_of_kernel (P : Program) (sites : AgendaSites P) (A : ℕ) (odd : Bool)
    (mode : validMode odd F)
    (kernel : ∀ (f : F[X]) (k : ℕ), Band f k → KernelReturns P odd (trialSpace A f.natDegree)
      (trialPrice A f.natDegree k (Fintype.card F)) f k) : BandChild P (bandConstant A) F := by
  intro f k scratch b
  let d := f.natDegree
  let q := Fintype.card F
  have run := compact_caller P sites (trialSpace A d) (trialPrice A d k q) odd mode f k
    b.monic b.squarefree b.positive b.index b.factors scratch
    (trial_returns P sites odd _ _ f k (kernel f k b))
  have factor : multiplier odd ≤ 6 := by cases odd <;> decide
  have fee : (multiplier odd*trialPrice A d k q)*d^2 ≤ bandConstant A*blockPrice d k q := by
    calc _ ≤ (6*A)*blockPrice d k q := by
              apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ factor))
              simp only [trialPrice,blockPrice]
              apply le_of_eq
              ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have room : 161*(d+1)+trialSpace A d ≤ bandConstant A*d*(d.sqrt+1) := by
    have positive : 0<d := b.positive
    have dom : d ≤ d*(d.sqrt+1) := Nat.le_mul_of_pos_right d (Nat.succ_pos _)
    unfold trialSpace bandConstant
    simp only [Nat.add_mul]
    have h1 := Nat.mul_le_mul_left 322 dom
    have h2 := Nat.mul_le_mul_right (d.sqrt+1) (Nat.mul_le_mul_right d (show A≤6*A by omega))
    rw [←Nat.mul_assoc] at h1
    omega
  have ef : ((multiplier odd*trialPrice A d k q : ℕ):ℝ≥0∞)*(d:ℝ≥0∞)^2 ≤
      (bandConstant A : ℝ≥0∞)*(blockPrice d k q:ℝ≥0∞) := by exact_mod_cast fee
  refine ⟨⟨run.1.1,run.1.2.1,run.1.2.2.1.trans ?_,?_⟩,run.2.trans ?_⟩
  · exact_mod_cast fee
  · intro j s reached
    exact (run.1.2.2.2 j s reached).trans (Nat.add_le_add_left room _)
  · exact_mod_cast fee

end ANTLocal.Ch20.FastFactor.Agenda
end
