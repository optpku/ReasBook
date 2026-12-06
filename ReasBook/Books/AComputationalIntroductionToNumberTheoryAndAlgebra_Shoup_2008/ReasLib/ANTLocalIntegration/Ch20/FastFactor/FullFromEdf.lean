/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FastFullTape
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FastFullBounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.DegreeClassBudget
import Mathlib.Tactic

/-! All caller stages of the fast Cantor–Zassenhaus variant, including the random
return to the agenda and the final recovery of the multiplicities from the SFD archive. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff
open ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open CantorZassenhaus CantorZassenhaus.Agenda
open scoped ENNReal
universe u

/-- A fast counted EDF child on the private input port suffices for the original
unrestricted monic factorization problem, including all physical callers and costs. -/
theorem full_counted_of_fast_edf (E : Program) (B : ℕ)
    (child : ∀ (F : Type u) [Field F] [Fintype F], BandChild E B F) :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 0 < f.natDegree →
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f]) (FullFactorization f)
          (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
          (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  obtain ⟨sf,dd,A,K,_,_,begin_⟩:=squarefree_fast_ddf
  let M:=K+B
  let p:=fastLayout sf dd
  let P:=fastFactorTape sf dd E M
  refine ⟨P,factorConstant A M,by unfold factorConstant;omega,?_⟩
  intro F _ _ f hm hd
  let d:=f.natDegree
  let q:=Fintype.card F
  let I:=polynomialInput [q] [f]
  obtain ⟨sfd,reset,ddf,boot,sites⟩:=fast_sites sf dd E M
  obtain ⟨i,j,s,t,book,bands,fuel,first,second,old⟩:=begin_ P p.reset p.ddf p.entry sfd reset ddf f hm hd
  have result:=old.expand (M:=M) (by dsimp [M];omega)
  have trace:=first.trans second
  obtain ⟨n,z,entry,ready,noFee⟩:=ready_after_fast_ddf P dd A M p.reset p.ddf p.entry f s t book bands fuel result hd
    (finite_after_path trace (FiniteMemory.initial I)) boot sites.clean
  have bm : B≤M := Nat.le_add_left _ _
  have finish:=all_fast_bands P E A B M p.wash p.load p.child p.ret p.drain p.fin bm (child F) sites f book
    result.split hd bands [] _ _ z 0 ready
  have all:=FromState.before (trace.trans entry) finish
  apply FromState.public_input (FromState.expand all ?_ ?_)
  · let R:=squarefreeProduct book
    let v:=FieldRAM.run dd (polynomialInput [q] [R]) fuel
    have zprice : z.fieldOps=v.fieldOps+s.fieldOps := noFee.trans result.bank.cost
    have groups := edf_agenda_budget result.classified q.size
    have charge : fastRemaining B d q bands ≤ B*(8*R.natDegree^3+R.natDegree^2*q.size)+Tag.postCharge d :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ groups) _
    have before := result.preserved.cost
    have after := result.cost
    have budget := fast_cost_budget A B M d R.natDegree q.size bm (radical_spec book result.split hd).2.2.2.1 hd
    have fees : z.fieldOps+fastRemaining B d q bands ≤ factorConstant A M*(d^3+d^2*q.size) := by
      rw [zprice,Nat.add_comm v.fieldOps s.fieldOps]
      exact (Nat.add_le_add (Nat.add_le_add before after) charge).trans budget
    change ((z.fieldOps+0:ℕ):ℝ≥0∞)+↑(fastRemaining B d q bands)≤
      (factorConstant A M:ℝ≥0∞)*((d:ℝ≥0∞)^3+(d:ℝ≥0∞)^2*(q.size:ℝ≥0∞))
    exact_mod_cast fees
  · exact (fast_space_budget A M d hd).trans (Nat.le_add_left _ _)

end ANTLocal.Ch20.FastFactor
