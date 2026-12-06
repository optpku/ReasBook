/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.DenseDdfCall
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation EDFMachine Berlekamp.Handoff
/-- On a run from the raw polynomial, the squarefree table stays in the
odd cells while DDF returns the degree bands in the even cells. The virtual
endpoint is retained to track costs on this very DDF trajectory. -/
structure SfdDdfResult {F : Type*} [Field F] [Fintype F] (f : F[X]) (C e go ret : ℕ)
    (atSfd atDdf : State F) (blocks bands : List (F[X]×ℕ)) (fuel : ℕ) : Prop where
  sfd : squarefreeDecomposition f blocks
  archive : OddArchive f blocks atSfd e C
  decomp : distinctDegreeDecomposition (squarefreeProduct blocks) bands
  output : factorizationOutput (FieldRAM.readOutput (FieldRAM.run DdfMachine.ddfProgram
    (polynomialInput [Fintype.card F] [squarefreeProduct blocks]) fuel)) bands
  done_ : (FieldRAM.run DdfMachine.ddfProgram
    (polynomialInput [Fintype.card F] [squarefreeProduct blocks]) fuel).status=.done
  bank : Banked go ret (max atSfd.fieldSpace (4*(f.natDegree+1))) (fun i => atSfd.naturals (oddCell i))
    (fun i => atSfd.fields (oddCell i)) (withPriorCharge atSfd.fieldOps (FieldRAM.run DdfMachine.ddfProgram
      (polynomialInput [Fintype.card F] [squarefreeProduct blocks]) fuel)) atDdf
  cost : (FieldRAM.run DdfMachine.ddfProgram (polynomialInput [Fintype.card F] [squarefreeProduct blocks])
    fuel).fieldOps≤56*(squarefreeProduct blocks).natDegree^3*Nat.size (Fintype.card F)
  space : (FieldRAM.run DdfMachine.ddfProgram (polynomialInput [Fintype.card F] [squarefreeProduct blocks])
    fuel).fieldSpace≤(polynomialInput [Fintype.card F] [squarefreeProduct blocks]).fields.length+
      (13*(squarefreeProduct blocks).natDegree+10)

theorem sfd_ddf_run :
    ∃ (body : FieldRAM.Program) (C : ℕ), 0<C ∧
    ∀ {F : Type*} [Field F] [Fintype F] (P : Program) (e go ret : ℕ)
      (_head : Placed P 0 (oddPrefix body e)) (_set : Placed P e (Reset.code e go))
      (_tape : Placed P go (bankCode go ret DdfMachine.ddfProgram)) (f : F[X]),
      f.Monic → 0<f.natDegree →
      ∃ (a b : ℕ) (s z : State F) (blocks bands : List (F[X]×ℕ)) (fuel : ℕ),
        DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) s a ∧ DetPath P s z b ∧
        SfdDdfResult f C e go ret s z blocks bands fuel := by
  obtain ⟨body,C,pos,main⟩:=odd_prefix_run
  refine ⟨body,C,pos,?_⟩
  intro F _ _ P e go ret head set tape f hm hp
  obtain ⟨a,s,blocks,initial,sfd,arch⟩:=main P e head f hm hp
  obtain ⟨b,z,bands,fuel,path,decomp,out,done_,bank,cost,space⟩:=
    call_ddf P e go ret C f blocks s set tape arch sfd hp
  exact ⟨a,b,s,z,blocks,bands,fuel,initial,path,sfd,arch,decomp,out,done_,bank,cost,space⟩
end ANTLocal.Ch20.CantorZassenhaus
