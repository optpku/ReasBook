/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.EvenReset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.DdfLinear
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation EDFMachine Berlekamp.Handoff
theorem charged_bank_run {F : Type*} [Field F] (body : FieldRAM.Program) (P : Program)
    (I : FieldRAM.Input F) {entry resume cap charge : ℕ} {kn : ℕ → ℕ} {kf : ℕ → F}
    (t : State F) (loc : Placed P entry (bankCode entry resume body))
    (init : Banked entry resume cap kn kf (withPriorCharge charge (FieldRAM.initial I)) t)
    (fuel : ℕ) (safe : (FieldRAM.run body I fuel).status≠.fault) :
    ∃ n u, DetPath P t u n ∧
      Banked entry resume cap kn kf (withPriorCharge charge (FieldRAM.run body I fuel)) u := by
  induction fuel with
  | zero => exact ⟨0,t,.nil _,init⟩
  | succ j ih =>
    let a := FieldRAM.run body I j
    change (FieldRAM.step body a).status≠.fault at safe
    have clean : a.status≠.fault := by
      intro bad
      simp [FieldRAM.step,bad] at safe
    obtain ⟨ticks,u,ran,corr⟩ := ih clean
    change Banked entry resume cap kn kf (withPriorCharge charge a) u at corr
    by_cases go : a.status=.running
    · have cs : (FieldRAM.step body (withPriorCharge charge a)).status≠.fault := by
        rw [step_prior_charge];exact safe
      obtain ⟨z,next,stop⟩ := bank_step body P loc corr go cs
      rw [step_prior_charge] at stop
      exact ⟨_,_,ran.trans next,stop⟩
    · exact ⟨ticks,u,ran,by simpa only [FieldRAM.run] using
        (show Banked entry resume cap kn kf (withPriorCharge charge (FieldRAM.step body a)) u by
          rwa [FieldRAM.step,if_pos go])⟩


/-- Input through the caller's actual private register layout; the canonical
DDF result is read from the same even bank that ran the fixed DDF program. -/
theorem call_ddf {F : Type*} [Field F] [Fintype F] (P : Program) (e go resume C : ℕ)
    (f : F[X]) (blocks : List (F[X]×ℕ)) (s : State F)
    (set : Placed P e (Reset.code e go)) (tape : Placed P go (bankCode go resume DdfMachine.ddfProgram))
    (arch : OddArchive f blocks s e C) (sfd : squarefreeDecomposition f blocks) (pos : 0<f.natDegree) :
    let R:=squarefreeProduct blocks
    let I:=polynomialInput [Fintype.card F] [R]
    ∃ (n : ℕ) (z : State F) (bands : List (F[X]×ℕ)) (fuel : ℕ),
      DetPath P s z n ∧ distinctDegreeDecomposition R bands ∧
      factorizationOutput (FieldRAM.readOutput (FieldRAM.run DdfMachine.ddfProgram I fuel)) bands ∧
      (FieldRAM.run DdfMachine.ddfProgram I fuel).status=.done ∧
      Banked go resume (max s.fieldSpace (4*(f.natDegree+1))) (fun i => s.naturals (oddCell i))
        (fun i => s.fields (oddCell i)) (withPriorCharge s.fieldOps (FieldRAM.run DdfMachine.ddfProgram I fuel)) z ∧
      (FieldRAM.run DdfMachine.ddfProgram I fuel).fieldOps≤56*R.natDegree^3*Nat.size (Fintype.card F) ∧
      (FieldRAM.run DdfMachine.ddfProgram I fuel).fieldSpace≤I.fields.length+(13*R.natDegree+10) := by
  classical
  let R:=squarefreeProduct blocks
  let D : EdFComplexity.DdfLoop F := ⟨R,(radical_spec blocks sfd pos).1,
    (radical_spec blocks sfd pos).2.1,(radical_spec blocks sfd pos).2.2.1⟩
  let I:=polynomialInput [Fintype.card F] [R]
  obtain ⟨q,ready,enter,init⟩:=Reset.prepare P e go resume C f blocks s set arch (radical_spec blocks sfd pos).2.2.2.1
  obtain ⟨out,bands,encoded,ddf,fuel,ops,space,⟨done,values,used,cap⟩,bound,room⟩:=
    CompactFactor.ddf_linear D
  obtain ⟨n,z,work,ended⟩:=charged_bank_run DdfMachine.ddfProgram P I ready tape init fuel
    (by change (FieldRAM.run DdfMachine.ddfProgram I fuel).status≠.fault;rw [done];decide)
  refine ⟨q+n,z,bands,fuel,enter.trans work,ddf,?_,done,ended,used.trans_le bound,cap.trans_le room⟩
  exact values.symm ▸ encoded
end ANTLocal.Ch20.CantorZassenhaus
