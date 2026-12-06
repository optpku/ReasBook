/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddTape
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators
variable {F : Type*} [Field F] [Fintype F]

theorem width_all_fields (P : Program) (e q : ℕ) (s : State F) (loc : Placed P e (oddWidthCode e))
    (pc : s.pc=e) (run : s.status=.running) (card : s.naturals cardReg=q) (pos : 0<q)
    (zero : s.naturals ctlZero=0) (one : s.naturals ctlOne=1) :
    ∃ z, DetPath P s z (3+(4*(q.size-1)+1)) ∧ z.pc=e+7 ∧ z.status=.running ∧
      z.naturals binaryWidthReg=q.size-1 ∧
      (∀ r,r≠binaryWidthReg → r≠Berlekamp.B2Machine.halvingReg → r≠Berlekamp.B2Machine.twoReg →
           z.naturals r=s.naturals r) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨pre,loop⟩ := placed_append loc
  let a := controlState logPrep s
  have ran : DetPath P s a 3 := control_run P e _ _ pre pc run
  have atLog : Berlekamp.B2Machine.LogAt a (e+3) q 0 := by
    refine ⟨?_,run,?_,?_,?_,?_⟩ <;> simp [a,logPrep,controlState,NatCommand.apply,NatCommand.effect,
       NatCommand.copy,pc,card,zero,one,Nat.add_assoc]
  obtain ⟨z,path,done,live,width,regs,fields,spent,space⟩ :=
    Berlekamp.B2Machine.log_loop_run P (e+3) q 0 a loop atLog
  have log : Nat.log 2 q=q.size-1 := by
    have bits := Nat.size_pos.mpr pos
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · apply Nat.lt_size.mp; omega
    · rw [Nat.sub_add_cancel (show 1≤q.size by omega)]; exact Nat.lt_size_self _
  rw [log] at path width
  refine ⟨z,ran.trans path,done.trans (by omega),live,by simpa using width,?_,fields,spent,space⟩
  intro r a1 a2 a3
  rw [regs r a2 a1]
  simp [a,logPrep,controlState,NatCommand.effect,NatCommand.apply,NatCommand.copy,Function.update_of_ne,a1,a2,a3]

theorem odd_initial (f : F[X]) (k : ℕ) (hm : f.Monic) (pos : 0<f.natDegree)
    :
    ∃ t s, countedRandomRun oddTape (polynomialInput [k,fieldCard F] [f]) t=PMF.pure (s,0) ∧
      Checkpoint f k s [] [f] ∧ s.fieldOps=0 := by
  let W := blockWidth f
  let q := fieldCard F
  let w := fieldWidth F
  obtain ⟨first,firstRan,pc,live,ops,space,regs,gap,width,cells⟩ :=
    boot_run oddTape f k q oddTape_sites.startup
  obtain ⟨s,lastRan,pcEnd,liveEnd,wEnd,nats,fields,spent,spaceEnd⟩ := width_all_fields oddTape 20 q first oddTape_sites.width
    pc live regs.card Fintype.card_pos regs.zero regs.one
  have ran := firstRan.trans lastRan
  refine ⟨15+6*W+(3+(4*w+1)),s,?_,⟨pcEnd,liveEnd,?_,?_,FactorAgenda.initial hm pos,?_,wEnd,?_,?_⟩,
    spent.trans ops⟩
  · rw [←countedPrefix_initial]
    exact ran.counted 0
  · apply regs.transport
    intro r hr
    simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    apply nats r <;> (dsimp only [binaryWidthReg,Berlekamp.B2Machine.halvingReg,Berlekamp.B2Machine.twoReg]; omega)
  · apply pool_initial_of_slot
    refine ⟨?_,le_rfl,?_⟩
    · rw [nats _ (by decide) (by decide) (by decide)]
      exact width
    · intro i hi
      rw [fields]
      simpa [poolAddress,blockWidth] using cells i hi
  · rw [GapZero,fields]
    exact gap
  · exact finite_after_path ran (FiniteMemory.initial _)
  · rw [spaceEnd]
    refine space.trans ?_
    exact space_at_most (FactorAgenda.initial hm pos (k:=k))


end ANTLocal.Ch20.CantorZassenhaus
