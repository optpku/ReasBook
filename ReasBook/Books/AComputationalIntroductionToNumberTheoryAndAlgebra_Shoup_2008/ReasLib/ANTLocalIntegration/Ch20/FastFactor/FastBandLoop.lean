/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FastBandStep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandLoop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff
open ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open CantorZassenhaus CantorZassenhaus.Agenda
open scoped ENNReal

structure FastSites (P E : Program) (M wash load call ret drain fin : ℕ) : Prop where
  clean : Placed P wash (clearDdfCode wash M)
  check : Placed P (wash+34) (chooseCode drain load)
  feed : Placed P load (Load.code load call call)
  children : Placed P call (randomBank call ret E)
  save : Placed P ret (Save.code ret ++ Advance.code wash)
  collect : Placed P drain (Drain.code drain)
  finish : Placed P fin (Tag.postCode fin)
  next : drain+56=fin

/-- Actual random-band iteration with a shared scrub-and-return address and exact
additive expected cost over the degree classes; the final tape restores multiplicities. -/
theorem all_fast_bands {F : Type*} [Field F] [Fintype F] (P E : Program) (A B M wash load call ret drain fin : ℕ)
    (bm : B≤M) (cert : BandChild E B F) (loc : FastSites P E M wash load call ret drain fin)
    (f : F[X]) (book : List (F[X]×ℕ)) (sfd : squarefreeDecomposition f book) (positive : 0<f.natDegree)
    (todo ys : List (F[X]×ℕ)) (h a : ℕ) (s : State F) (draws : ℕ)
    (r : Ready (fastRoom A M f.natDegree) (wash+34) f book todo ys h a s) :
    FromState P (s,draws) (FullFactorization f)
      (countedCost (s,draws)+(fastRemaining B f.natDegree (Fintype.card F) todo:ℕ)) (capacity (fastRoom A M f.natDegree) f.natDegree) := by
  let C := fastRoom A M f.natDegree
  induction todo generalizing ys h a s draws with
  | nil =>
    obtain ⟨z,move,ready,spent⟩:=route P drain load s loc.check r
    have go : Ready C drain f book [] ys h a z:=ready
    have tail:=finish_bands loc.collect loc.finish loc.next sfd positive draws go
    have same:countedCost (z,draws)=countedCost (s,draws):=by simp only [countedCost,totalFieldOperations,spent]
    rw [same] at tail
    apply FromState.before move
    simpa only [remaining,fastRemaining,List.map_nil,List.sum_nil,RadicalProduct.degSum,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] using tail
  | cons item rest ih =>
    rcases item with ⟨g,k⟩
    obtain ⟨z,move,ready,spent⟩:=route P drain load s loc.check r
    have go : Ready C load f book ((g,k)::rest) ys h a z:=ready
    have tail:=one_fast_band P E C B M wash load call ret bm cert f g k book rest ys h a z draws sfd positive
      (fastRoom_bound A M f.natDegree) go loc.feed loc.children loc.clean loc.save
      (fun n h a s d ready => ih n h a s d ready)
    have same:countedCost (z,draws)=countedCost (s,draws):=by simp only [countedCost,totalFieldOperations,spent]
    rw [same] at tail
    exact FromState.before move tail

end ANTLocal.Ch20.FastFactor
