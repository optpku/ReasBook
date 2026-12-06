/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandStep
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda
open Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer
open ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

structure LoopSites (P : Program) (head load even odd ret drain fin : ℕ) : Prop where
  check : Placed P head (chooseCode drain load)
  feed : Placed P load (Load.code load even odd)
  evenP : Placed P even (randomBank even ret (CompactFactor.tape false))
  oddP : Placed P odd (randomBank odd ret (CompactFactor.tape true))
  save : Placed P ret (Save.code ret ++ Advance.code head)
  collect : Placed P drain (Drain.code drain)
  finish : Placed P fin (Tag.postCode fin)
  next : drain+56=fin

theorem finish_bands {F : Type*} [Field F] [Fintype F] {P : Program} {C drain fin : ℕ}
    {f : F[X]} {book ys : List (F[X]×ℕ)} {h a : ℕ} {s : State F}
    (read : Placed P drain (Drain.code drain)) (write : Placed P fin (Tag.postCode fin)) (offset : drain+56=fin)
    (sfd : squarefreeDecomposition f book) (positive : 0<f.natDegree) (draws : ℕ)
    (r : Ready C drain f book [] ys h a s) : FromState P (s,draws) (FullFactorization f)
    (countedCost (s,draws)+(remaining f.natDegree (Fintype.card F) ([] : List (F[X]×ℕ)):ℕ)) (capacity C f.natDegree) := by
  obtain ⟨n,v,ran,pc,live,source,spent,room⟩:=Drain.run P drain (f.natDegree+1) (Fintype.card F) h a book ys s
    read r.atPc r.live r.regs r.layers
  have fld:=r.window.ydata
  have limit:v.fieldSpace≤capacity C f.natDegree:=room.trans (max_le r.cap
    ((show yieldA (f.natDegree+1)+2*(blockData ys).length+1≤yieldA (f.natDegree+1)+4*(f.natDegree+1)+1 by omega).trans
      (saved_room ..)))
  obtain ⟨prod,good,nd⟩:=r.math.finish (radical_spec book sfd positive).2.1
  obtain ⟨k,z,path,stop,out,charge,cap⟩:=Tag.complete_output_cap P fin ((8*C+400000)*(f.natDegree+1)) f book _ v write (pc.trans offset)
    live (finite_after_path ran r.mem) limit (Nat.mul_le_mul_right _ (by omega)) positive sfd prod good nd source
  have terminal:=FromState.at_halt (P:=P) (a:=(z,draws)) stop cap out
  apply FromState.before (ran.trans path)
  apply FromState.expand terminal _ le_rfl
  change ((z.fieldOps+draws:ℕ):ℝ≥0∞)≤(↑(s.fieldOps+draws):ℝ≥0∞)+↑(remaining _ _ ([] : List (F[X]×ℕ)))
  norm_cast
  simp only [remaining,List.map_nil,RadicalProduct.degSum,Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
  omega

theorem all_bands {F : Type*} [Field F] [Fintype F] (P : Program) (C head load even odd ret drain fin : ℕ)
    (loc : LoopSites P head load even odd ret drain fin) (f : F[X]) (book : List (F[X]×ℕ))
    (sfd : squarefreeDecomposition f book) (positive : 0<f.natDegree)
    (todo ys : List (F[X]×ℕ)) (h a : ℕ) (s : State F) (draws : ℕ)
    (r : Ready C head f book todo ys h a s) : FromState P (s,draws) (FullFactorization f)
      (countedCost (s,draws)+(remaining f.natDegree (Fintype.card F) todo:ℕ)) (capacity C f.natDegree) := by
  induction todo generalizing ys h a s draws with
  | nil =>
    obtain ⟨z,move,ready,spend⟩:=route P drain load s loc.check r
    have go : Ready C drain f book [] ys h a z:=ready
    have tail:=finish_bands loc.collect loc.finish loc.next sfd positive draws go
    have same:countedCost (z,draws)=countedCost (s,draws):=by simp only [countedCost,totalFieldOperations,spend]
    rw [same] at tail
    exact FromState.before move tail
  | cons item rest ih =>
    rcases item with ⟨g,k⟩
    obtain ⟨z,move,ready,spend⟩:=route P drain load s loc.check r
    have go : Ready C load f book ((g,k)::rest) ys h a z:=ready
    have tail:=one_band P C head load even odd ret f g k book rest ys h a z draws sfd positive go
      loc.feed loc.evenP loc.oddP loc.save (fun n h a s d ready => ih n h a s d ready)
    have same:countedCost (z,draws)=countedCost (s,draws):=by simp only [countedCost,totalFieldOperations,spend]
    rw [same] at tail
    exact FromState.before move tail

end ANTLocal.Ch20.CantorZassenhaus.Agenda
