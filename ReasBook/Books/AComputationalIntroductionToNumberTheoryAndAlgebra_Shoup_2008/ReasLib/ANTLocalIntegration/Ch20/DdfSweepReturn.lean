/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfFixedRound
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine DdfMachine
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP

def returnControls : List Assignment :=
  [.add 67 65 63, .add 68 65 65, .add 68 68 67, .add 69 65 62]

def returnCode (entry next finish : ℕ) : Program :=
  controlTape returnControls ++ bufferTape (entry+4) true ++
  [.natAdd 90 90 63, .branchNatLt 90 65 next finish]

theorem return_correct {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (t entry next finish d j q : ℕ)
    (f h x : F[X])
    (fetch : ∀ i<12, code[entry+i]?=(returnCode entry next finish)[i]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (zero : (run code input t).naturals 62=0)
    (one : (run code input t).naturals 63=1)
    (card : (run code input t).naturals 64=q)
    (degree : (run code input t).naturals 65=d)
    (index : (run code input t).naturals 90=j)
    (banks : PowerBanks (run code input t) d f h x) :
    let z:=run code input (t+4+(6*d+1)+2)
    z.pc=(if j+1<d then next else finish) ∧ z.status=.running ∧
    z.naturals 62=0 ∧ z.naturals 63=1 ∧ z.naturals 64=q ∧ z.naturals 65=d ∧
    z.naturals 90=j+1 ∧ (∀ i<d+1,z.fields i=f.coeff i) ∧
    (∀ i<d,z.fields (d+1+i)=x.coeff i) ∧ z.fieldOps=(run code input t).fieldOps := by
  let s:=run code input t
  have cf (i : ℕ) (hi : i<returnControls.length) :
      code[entry+i]?=(controlTape returnControls)[i]? := by
    rw [fetch i (by change i<4 at hi;omega)]
    unfold returnCode
    rw [List.append_assoc]
    exact List.getElem?_append_left (by change i<4;change i<4 at hi;exact hi)
  have bf (i : ℕ) (hi : i<6) :
      code[entry+4+i]?=(bufferTape (entry+4) true)[i]? := by
    rw [Nat.add_assoc,fetch (4+i) (by omega)]
    change ((controlTape returnControls ++ bufferTape (entry+4) true)++_)[4+i]?=_
    rw [List.append_assoc,List.getElem?_append_right (by change 4≤4+i;omega)]
    rw [show (controlTape returnControls).length=4 from rfl, Nat.add_sub_cancel_left]
    change (bufferTape (entry+4) true++_)[i]?=_
    exact List.getElem?_append_left (by change i<6;exact hi)
  have prep:=controls_on_run code input t entry returnControls cf pc live
  change run code input (t+4)=afterControls (run code input t) returnControls at prep
  have frame : BufferEntry (run code input (t+4)) (entry+4) (d+1) (3*d+1) d := by
    rw [prep]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [afterControls,returnControls,Assignment.apply,nextNat,pc,live,degree,one,zero] <;> omega
  have b:=buffer_on_run code input (t+4) (entry+4) (d+1) (3*d+1) d true bf frame (fun _ => .inl (by omega))
  let m:=run code input (t+4+(6*d+1))
  have kept (i : ℕ) (a : i≠67) (b' : i≠68) (c : i≠69) : m.naturals i=s.naturals i := by
    rw [b.registers i a b' c,prep]
    simp [afterControls,returnControls,Assignment.apply,nextNat,s,Function.update_of_ne a,Function.update_of_ne b',Function.update_of_ne c]
  have mpc : m.pc=entry+10 := by exact b.pc.trans (by omega)
  have mone : m.naturals 63=1 := (kept 63 (by decide) (by decide) (by decide)).trans one
  have md : m.naturals 65=d := (kept 65 (by decide) (by decide) (by decide)).trans degree
  have mj : m.naturals 90=j := (kept 90 (by decide) (by decide) (by decide)).trans index
  have g0 : code[entry+10]?=some (.natAdd 90 90 63) := by exact fetch 10 (by decide)
  have g1 : code[entry+11]?=some (.branchNatLt 90 65 next finish) := by exact fetch 11 (by decide)
  have mlive : m.status=.running := b.live
  have final : run code input (t+4+(6*d+1)+2)=
      {m with pc:=if j+1<d then next else finish, naturals:=Function.update m.naturals 90 (j+1)} := by
    change step code (step code m)=_
    simp [step,mpc,mlive,g0,g1,nextNat,mj,mone,md,Nat.add_assoc]
  dsimp only
  rw [final]
  refine ⟨rfl,b.live,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using (kept 62 (by decide) (by decide) (by decide)).trans zero
  · simpa using mone
  · simpa using (kept 64 (by decide) (by decide) (by decide)).trans card
  · simpa using md
  · simp
  · intro i hi
    rw [b.frame i (.inl hi),prep]
    exact banks.modulus i hi
  · intro i hi
    rw [b.output i hi,prep]
    simpa [afterControls,returnControls,Assignment.apply,nextNat] using banks.acc i hi
  · rw [b.charge,prep]
    rfl
end ANTLocal.Ch20.DdfFullSweepLower
