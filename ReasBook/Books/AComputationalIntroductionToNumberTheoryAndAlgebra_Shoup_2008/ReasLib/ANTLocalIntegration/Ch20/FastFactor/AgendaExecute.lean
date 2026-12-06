/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.AgendaKernel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.AgendaProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SampledTrialShadow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Agenda
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput CantorZassenhaus CompactFactor Berlekamp.B2Machine
open Proposal Proposal.TrialAccounting Proposal.RejectionLoop EDFAccounting
open scoped ENNReal

private theorem dispatch_reg {F : Type*} (s : State F) (q i : ℕ) (h : i≠790) (j : i≠791) :
    (dispatchState s q).naturals i=s.naturals i := by
  simp [dispatchState,FieldRAM.nextNat,Function.update_of_ne,j,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem run_kernel {F : Type*} [Field F] [Fintype F] (A : ℕ) (f : F[X]) (k : ℕ)
    (feeCap : ∀ d, 0<k → k<d → d≤f.natDegree →
      trialCost (oddMode (Fintype.card F)) d k (Fintype.card F) (fieldWidth F)+d ≤
        trialPrice A f.natDegree k (Fintype.card F)*d^2)
    (roomCap : ∀ d, 0<k → k<d → d≤f.natDegree → FastFactor.trialSpace (f.natDegree+1) d ≤
      Agenda.trialSpace A f.natDegree) :
    KernelReturns program (oddMode (Fintype.card F)) (Agenda.trialSpace A f.natDegree)
      (trialPrice A f.natDegree k (Fintype.card F)) f k := by
  intro _ g n s done tail u a sample hk large
  let q := Fintype.card F
  let W := f.natDegree+1
  let d := g.natDegree
  let odd := oddMode q
  let e := if q%2=0 then evenPC else oddPC
  let v := dispatchState u.1 q
  have gm := (sample.resident.agenda.positive g (by simp)).1
  have fits : d≤f.natDegree := Nat.le_of_succ_le_succ (sample.resident.agenda.width (p:=g) (by simp))
  have extentEq : extent (done++g::tail)=f.natDegree := sample.resident.agenda.totalDegree
  have path := dispatch_run program u.1 q program_sites sample.pc sample.resident.live
    sample.resident.controls.card sample.resident.controls.zero
  have site : Placed program e (sampledFastTrialCode odd e splitPC) := by
    by_cases even : q%2=0
    · simpa only [e,odd,oddMode,even,ne_eq,not_true_eq_false,decide_false,↓reduceIte] using program_sites.even
    · simpa only [e,odd,oddMode,even,ne_eq,not_false_eq_true,decide_true,↓reduceIte] using program_sites.odd_
  have ep : 0<e := by dsimp only [e];split <;> decide
  have ctrl : AgendaControls v W k q 0 1 := sample.resident.controls.transport (by
    intro r hr
    apply dispatch_reg <;> simp_all [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne] <;> omega)
  have reg (r : ℕ) (lo : r<790 ∨ 791<r) : v.naturals r=u.1.naturals r :=
    dispatch_reg _ _ _ (by omega) (by omega)
  have ports : TracePorts v d := sample.ports.congr (fun r hr => reg _ (.inl (by simp at hr;omega)))
  have mem : TraceMemory v d g (ANTLocal.Ch18.boundedPolynomial a) 0 :=
    ⟨sample.mem.modulus,sample.mem.sample,sample.mem.trace,sample.mem.workZero⟩
  obtain ⟨t,z,law,out⟩ := sampled_fast_trial_after_sample odd (valid_odd_mode F) program e splitPC W k u.2
    g a v gm hk large ep program_positive site rfl sample.resident.live (finite_after path sample.resident.memory)
    ctrl ((reg _ (.inl (by decide))).trans sample.resident.width) ports mem
  refine ⟨4+t,z,?_,?_⟩
  · rw [continuation_add,path.counted u.2,PMF.pure_bind,←advance_pure_eq_continuation]
    exact law
  change SplitReturn f g (trialDivisor odd g k a) k _ _ done tail u.1 z
  have savedRegister (r : ℕ) (mem : r∈protectedRegs) : z.naturals r=u.1.naturals r := by
    have class_ : r∈savedCallerRegs ∨ r=ctlZero ∨ r=ctlOne := by
      simp [protectedRegs,savedCallerRegs,strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,
        ctlZero,ctlOne,slotAdr,stopAdr,leafCount,binaryWidthReg] at mem ⊢
      tauto
    rcases class_ with saved|rfl|rfl
    · exact (out.savedRegs _ saved).trans (reg _ (.inl (by simp [savedCallerRegs] at saved;omega)))
    · exact out.zero.trans (reg _ (.inl (by decide)))
    · exact out.one.trans (reg _ (.inl (by decide)))
  have co := out.rightDegree
  let h := trialDivisor odd g k a
  have sum : h.natDegree+(g/h).natDegree=g.natDegree := by
    rw [←natDegree_mul out.leftMono.ne_zero out.rightMono.ne_zero,out.product]
  refine ⟨out.pc,out.live,savedRegister,fun i => (out.tags _ (by dsimp [tagAddress];omega)).trans
    (reg _ (.inr (by dsimp [tagAddress];omega))),?_,?_,?_,out.leftDegree,out.leftMono,
    out.rightMono,out.product,fun i hi => out.leftCoefficients _ (by change i<h.natDegree at hi;omega),
    fun i hi => out.rightCoefficients _ (by change i<(g/h).natDegree at hi;change i<g.natDegree+1-h.natDegree;omega),?_⟩
  · intro j interval
    apply out.preservedFields
    · dsimp [B,poolStart] at interval;dsimp [d] at fits;omega
    · rw [extentEq] at interval
      dsimp [trialSrc,W,B,poolStart] at *;omega
  · exact out.space.trans (max_le sample.resident.space ((roomCap d hk large fits).trans (Nat.le_add_left _ _)))
  · exact (out.savedRegs _ (by decide)).trans ((reg _ (.inl (by decide))).trans sample.width)
  · have cost := out.charge
    have bound := feeCap d hk large fits
    change z.fieldOps ≤ u.1.fieldOps+trialCost odd d k q (fieldWidth F) at cost
    change trialCost odd d k q (fieldWidth F)+d ≤ trialPrice A f.natDegree k q*d^2 at bound
    change z.fieldOps+d ≤ u.1.fieldOps+trialPrice A f.natDegree k q*d^2
    omega

end ANTLocal.Ch20.FastFactor.Agenda
end
