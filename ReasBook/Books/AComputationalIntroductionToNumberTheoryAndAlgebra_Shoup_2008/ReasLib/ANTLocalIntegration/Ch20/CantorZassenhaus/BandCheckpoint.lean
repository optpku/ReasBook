/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandAdvance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandDrain
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankContract
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda
open Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer
open ANTLocal.Ch19 Proposal Proposal.TrialAccounting
open scoped ENNReal

structure Ready {F : Type*} [Field F] [Fintype F] (C pc : ℕ) (f : F[X])
    (book todo ys : List (F[X]×ℕ)) (h a : ℕ) (s : State F) : Prop where
  atPc : s.pc=pc
  live : s.status=.running
  mem : FiniteMemory s
  cap : s.fieldSpace≤capacity C f.natDegree
  empty : ∀ i, operandLimit (f.natDegree+1) ≤ i → s.fields (2*i)=0
  regs : Regs s (f.natDegree+1) (Fintype.card F) book.length todo.length h a (blockHeaders ys).length (blockData ys).length
  layers : Layers s (f.natDegree+1) h a book todo ys
  window : Windows (f.natDegree+1) h a todo ys
  math : MathState (squarefreeProduct book) todo ys

def chooseCode (done_ next : ℕ) : Program := [det (.natConst 145 0),det (.branchNatEq todoWord 145 done_ next)]
theorem route {F : Type*} [Field F] [Fintype F] {f : F[X]} {book todo ys : List (F[X]×ℕ)} {h a C e : ℕ}
    (P : Program) (done_ next : ℕ) (s : State F) (loc : Placed P e (chooseCode done_ next))
    (r : Ready C e f book todo ys h a s) :
    ∃ z, DetPath P s z 2 ∧ Ready C (if todo.length=0 then done_ else next) f book todo ys h a z ∧
      z.fieldOps=s.fieldOps := by
  let t:=NatCommand.apply (.constant 145 0) s
  have path : DetPath P s t 1 := by
    apply control_run P e [.constant 145 0] s _ r.atPc r.live
    intro i less; change i<1 at less; obtain rfl:i=0:=by omega
    exact loc 0 (by simp [chooseCode])
  have atT:t.pc=e+1:=by simp [t,NatCommand.apply,r.atPc]
  have t0:t.naturals 145=0:=by simp [t,NatCommand.apply,NatCommand.effect]
  have count:t.naturals todoWord=todo.length:=by simp [t,NatCommand.apply,NatCommand.effect,r.regs.count]
  have br:=B2Machine.eq_branch_run P t (show P[e+1]?=some (det (.branchNatEq todoWord 145 done_ next)) from loc 1 (by simp [chooseCode])) atT r.live
  rw [count,t0] at br
  let z:State F:={t with pc:=if todo.length=0 then done_ else next}
  have go:DetPath P s z 2:=path.trans br
  have n(i)(hi:Durable i) : z.naturals i=s.naturals i :=by
    unfold Durable at hi;simp (disch:=omega) [z,t,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  exact ⟨z,go,⟨rfl,r.live,finite_after_path go r.mem,r.cap,r.empty,r.regs.frame n,r.layers.frame r.window n (by intros;rfl),r.window,r.math⟩,rfl⟩

theorem FromState.expand {F : Type*} [Field F] [Fintype F] {P : Program} {a : State F×ℕ}
    {spec : FieldRAM.Output F→Prop} {B K : ℝ≥0∞} {room S : ℕ}
    (before : FromState P a spec B room) (cost : B≤K) (space : room≤S) : FromState P a spec K S :=
  ⟨before.terminate,before.cost.trans cost,fun n z hz=>⟨((before.safe n z hz).1).trans space,(before.safe n z hz).2⟩⟩

def remaining (D q : ℕ) {F : Type*} [Field F] (todo : List (F[X]×ℕ)) :=
  846*D^2*RadicalProduct.degSum (todo.map Prod.fst)*Nat.size q+Tag.postCharge D

theorem size_child (D d : ℕ) (small : d≤D) : d+1+161*(d+1)≤operandLimit (D+1) := by
  unfold operandLimit;omega

theorem room_child (D C : ℕ) : 2*operandLimit (D+1)≤capacity C D:=by
  unfold operandLimit capacity; nlinarith only [Nat.zero_le (C*(D+1))]

theorem saved_room (D C : ℕ) : yieldA (D+1)+4*(D+1)+1≤capacity C D:=by
  unfold yieldA capacity
  nlinarith only [Nat.zero_le (C*(D+1)),Nat.mul_le_mul_left (D+1) (show 1≤D+1 by omega)]

end ANTLocal.Ch20.CantorZassenhaus.Agenda
