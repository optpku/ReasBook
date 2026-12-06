/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.EvenReset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.MultiplicityRestore
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine Polynomial

def oddFinish (body : FieldRAM.Program) := 12+8*(RandomFieldRAM.deterministicCode (closedRadical body)).length

def readyCode (body : FieldRAM.Program) (go : ℕ) : Program :=
  oddPrefix body (oddFinish body) ++ Reset.code (oddFinish body) go

private theorem odd_length (body : FieldRAM.Program) (resume : ℕ) : (oddPrefix body resume).length=oddFinish body := by
  simp only [oddPrefix,List.length_append,List.length_singleton,Odd.bankCode_length]
  change 11+(1+8*_) = _
  unfold oddFinish
  omega

/-- A single physical deterministic prefix evolves from the original monic
polynomial to the canonical randomized square-free input. The archive supplies
the widths, multiplicities and actual coefficients for postprocessing. -/
theorem sfd_random_entry :
    ∃ (body : FieldRAM.Program) (C : ℕ), 0<C ∧
    ∀ {F : Type*} [Field F] [Fintype F] (P : Program) (go resume : ℕ) (loc : Placed P 0 (readyCode body go))
      (f : F[X]), f.Monic → 0<f.natDegree →
      ∃ (n : ℕ) (s t : State F) (bs : List (F[X]×ℕ)), DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) t n ∧
        squarefreeDecomposition f bs ∧ OddArchive f bs s (oddFinish body) C ∧
        Banked go resume (max s.fieldSpace (4*(f.natDegree+1)))
          (fun i => s.naturals (oddCell i)) (fun i => s.fields (oddCell i))
          (withPriorCharge s.fieldOps (FieldRAM.initial
            (polynomialInput [Fintype.card F] [squarefreeProduct bs]))) t := by
  obtain ⟨body,C,pos,first⟩ := odd_prefix_run
  refine ⟨body,C,pos,?_⟩
  intro F _ _ P go resume loc f hm hp
  obtain ⟨pre,branch⟩ := placed_append loc
  have atReset : Placed P (oddFinish body) (Reset.code (oddFinish body) go) := by
    simpa only [Nat.zero_add,odd_length] using branch
  obtain ⟨n,s,bs,start,sfd,store⟩ := first P _ pre f hm hp
  obtain ⟨_,_,_,bound,_⟩ := radical_spec bs sfd hp
  obtain ⟨k,t,path,bank⟩ := Reset.prepare P _ go resume C f bs s atReset store bound
  exact ⟨_,s,t,bs,start.trans path,sfd,store,bank⟩

end ANTLocal.Ch20.Berlekamp.Handoff
end
