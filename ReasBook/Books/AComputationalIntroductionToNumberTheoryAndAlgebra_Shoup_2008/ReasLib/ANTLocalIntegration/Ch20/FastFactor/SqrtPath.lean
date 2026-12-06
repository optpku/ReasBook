/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SqrtControl
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Tactic

/-! The integer square-root controller can also be embedded in a stochastic caller.
Its deterministic path does not change the random-draw count. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation EDFMachine Berlekamp.B2Machine

private theorem nat_path {F : Type*} [Field F] (P : Program) (s : State F) (c : NatCommand)
    {e : ℕ} (f : P[e]?=some (det c.emit)) (p : s.pc=e) (live : s.status=.running) :
    DetPath P s (c.apply s) 1 := by
  have op : P[s.pc]?=some (det c.emit) := by simpa only [p] using f
  apply DetPath.one op
  rw [FieldRAM.step,if_neg (by simpa using live),det_fetch op]
  cases c <;> rfl

theorem sqrt_control_path {F : Type*} [Field F] (P : Program) (s : State F) (e d : ℕ)
    (site : Placed P e (deterministic (sqrtControlCode e))) (pc : s.pc=e) (go : s.status=.running)
    (degree : s.naturals 60=d) : ∃ n z, DetPath P s z n ∧ z.pc=e+7 ∧ z.status=.running ∧
    z.naturals 85=Nat.sqrt d+1 ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
    ∀ i, i≠63 → i≠64 → i≠85 → i≠86 → z.naturals i=s.naturals i := by
  have f0 : P[e]?=some (det (.natConst 63 1)) := site 0 (show 0 < 7 by decide)
  have f1 : P[e+1]?=some (det (.natConst 85 1)) := site 1 (show 1 < 7 by decide)
  have f2 : P[e+2]?=some (det (.natMul 86 85 85)) := site 2 (show 2 < 7 by decide)
  have f3 : P[e+3]?=some (det (.branchNatLt 60 86 (e+6) (e+4))) := site 3 (show 3 < 7 by decide)
  have f4 : P[e+4]?=some (det (.natAdd 85 85 63)) := site 4 (show 4 < 7 by decide)
  have f5 : P[e+5]?=some (det (.jump (e+2))) := site 5 (show 5 < 7 by decide)
  have f6 : P[e+6]?=some (det (.natAdd 64 85 63)) := site 6 (show 6 < 7 by decide)
  let state (i : ℕ) : State F :=
    {s with pc:=e+2, naturals:=Function.update (Function.update
      (Function.update s.naturals 63 1) 85 (i+1)) 86 (if i=0 then s.naturals 86 else i*i)}
  have iter (i : ℕ) (lim : i≤d.sqrt) : ∃ n,DetPath P s (state i) n := by
    induction i with
    | zero =>
      let a := (NatCommand.constant 63 1).apply s
      let b := (NatCommand.constant 85 1).apply a
      have pa := nat_path P s (.constant 63 1) f0 pc go
      have pb := nat_path P a (.constant 85 1) f1 (by simp [a,NatCommand.apply,pc]) go
      suffices b=state 0 by exact ⟨_,by rw [←this];exact pa.trans pb⟩
      dsimp [b,a,state,NatCommand.apply,NatCommand.effect]
      simp [pc]
    | succ i ih =>
      obtain ⟨n,done⟩ := ih (by omega)
      let a := (NatCommand.mul 86 85 85).apply (state i)
      let b := {a with pc:=e+4}
      let c := (NatCommand.add 85 85 63).apply b
      let v := {c with pc:=e+2}
      have pa := nat_path P (state i) (.mul 86 85 85) f2 rfl go
      have pb := lt_branch_run P a f3 (by simp [a,state,NatCommand.apply,Nat.add_assoc]) go
      have cmp : ¬a.naturals 60<a.naturals 86 := by
        simpa [a,state,NatCommand.apply,NatCommand.effect,degree] using Nat.not_lt.mpr (Nat.le_sqrt.mp lim)
      rw [if_neg cmp] at pb
      have qc := nat_path P b (.add 85 85 63) f4 rfl go
      have pd := jump_run P c f5 (by simp [c,b,NatCommand.apply,Nat.add_assoc]) go
      have final : v=state (i+1) := by
        simp [v,c,b,a,state,NatCommand.apply,NatCommand.effect,Function.update_comm (show (85:ℕ)≠86 by decide),
          Function.update_idem]
      exact ⟨_,by rw [←final];exact (((done.trans pa).trans pb).trans qc).trans pd⟩
  let i := d.sqrt
  obtain ⟨n,loop⟩ := iter i le_rfl
  let a := (NatCommand.mul 86 85 85).apply (state i)
  let b := {a with pc:=e+6}
  let z := (NatCommand.add 64 85 63).apply b
  have pa := nat_path P (state i) (.mul 86 85 85) f2 rfl go
  have pb := lt_branch_run P a f3 (by simp [a,state,NatCommand.apply,Nat.add_assoc]) go
  have cmp : a.naturals 60<a.naturals 86 := by
    simpa [a,state,NatCommand.apply,NatCommand.effect,degree,i] using Nat.lt_succ_sqrt d
  rw [if_pos cmp] at pb
  have end_ := nat_path P b (.add 64 85 63) f6 rfl go
  refine ⟨_,z,((loop.trans pa).trans pb).trans end_,rfl,go,?_,rfl,rfl,rfl,?_⟩
  · simp [z,b,a,state,NatCommand.apply,NatCommand.effect,i]
  · intro j h1 h2 h3 h4
    simp [z,b,a,state,NatCommand.apply,NatCommand.effect,Function.update_of_ne,h1,h2,h3,h4]

end ANTLocal.Ch20.FastFactor
