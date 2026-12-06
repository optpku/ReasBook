/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSamplingSafety
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposalTrial
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFProposal
open ANTLocal
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM (runSegment NoOracle)
open SEFFairWord (live emit)
open SEFProduct
open ANT.Ch4.AdaptiveDivision.StoreSafety (StoreBound)
private theorem projection {P : RandomIntRAM.Program} {pc : ℕ} {op : IntRAM.Instruction}
    (i : P.getD pc (.deterministic .halt)=.deterministic op) :
    (RandomIntRAM.deterministicCode P).getD pc .halt=op := by
  simp only [RandomIntRAM.deterministicCode,List.getD_eq_getElem?_getD,List.getElem?_map] at *
  cases u : P[pc]? with
  | none => simpa [u] using i
  | some ins => simp only [u,Option.getD_some] at i;subst ins;simp

private theorem updated {m:Memory} {B i:ℕ} {v:ℤ} (h:StoreBound B m) (hv:v.natAbs≤B):
    StoreBound B (Function.update m i v):=by
  intro j;by_cases same:j=i
  · subst j;simpa using hv
  · rw [Function.update_of_ne same];exact h j

theorem bank_bound (P : RandomIntRAM.Program) (pc r a w t B : ℕ) (m : Memory)
    (no : NoOracle P) (loc : Located P pc (bankCode pc r)) (base : m r=(a:ℤ))
    (width : m 196=(w:ℤ)) (lo : 2 ≤ a) (room:a+w≤B) (safe:StoreBound B m):
    ∀j≤4*w+3,∀z∈(runSegment P (live pc m t) j).support,StoreBound B z.core.memory:=by
  obtain ⟨init,draw⟩ := splitLocated (xs:=setup r) loc
  have i0 : P.getD pc (.deterministic .halt)=.deterministic (.arithmetic .add (.direct r) (.constant 0) (.direct 0)) :=
    init 0 (by change 0<2;decide)
  have i1 : P.getD (pc+1) (.deterministic .halt)=.deterministic (.arithmetic .add (.direct 0) (.direct 196) (.direct 1)) :=
    init 1 (by change 1<2;decide)
  let m' := Function.update m 0 (a:ℤ)
  have s0 : RandomIntRAM.step P RandomIntRAM.noOracles (live pc m t)=PMF.pure (live (pc+1) m' (t+1)) := by
    simp only [RandomIntRAM.step,live,ne_eq,not_true_eq_false,if_false,i0,IntRAM.step,projection i0,IntRAM.read,IntRAM.address,IntRAM.arithmetic,base];simp [m']
  have s1 : RandomIntRAM.step P RandomIntRAM.noOracles (live (pc+1) m' (t+1))=
      PMF.pure (live (pc+2) (prepared a w m) (t+2)) := by
    simp only [RandomIntRAM.step,live,ne_eq,not_true_eq_false,if_false,i1,IntRAM.step,projection i1,IntRAM.read,IntRAM.address,IntRAM.arithmetic];simp [m',width,prepared]
  have setupDone : runSegment P (live pc m t) 2=PMF.pure (live (pc+2) (prepared a w m) (t+2)) := by
    simp only [runSegment,PMF.pure_bind,s0,s1]

  have mid:StoreBound B m':=updated safe (by simpa only[Int.natAbs_natCast]using(show a≤B by omega))
  have ready:StoreBound B (prepared a w m):=updated mid (by simpa only[Int.natAbs_natCast]using room)
  intro j hj z hz
  by_cases early:j<2
  · interval_cases j
    · simp only[runSegment,PMF.mem_support_pure_iff]at hz
      subst z;exact safe
    · simp only[runSegment,PMF.pure_bind,s0,PMF.mem_support_pure_iff]at hz
      subst z;exact mid
  · rw[show j=2+(j-2) by omega,segments,setupDone,PMF.pure_bind]at hz
    exact SEFSamplingSafety.sample_bound P (pc+2) a w (t+2) B _ no
      (fun i=>draw i.val i.isLt) lo (by simp[prepared]) (by simp[prepared]) room ready
      (j-2) (by omega) z hz

theorem pair_bound (P:RandomIntRAM.Program) (pc w time n y t f B:ℕ) (m:Memory)
    (no:NoOracle P) (loc:Located P pc (pairCode pc)) (s:Ready n y w t f B m):
    ∀j≤8*w+6,∀z∈(runSegment P (live pc m time) j).support,StoreBound B z.core.memory:=by
  obtain ⟨first,last⟩:=splitLocated (xs:=bankCode pc 190) loc
  have room0:bank w 0+w≤B:=by have:=s.room;dsimp[bank,binaryStop]at *;omega
  have room1:bank w 1+w≤B:=by have:=s.room;dsimp[bank,binaryStop]at *;omega
  intro j hj z hz
  by_cases early:j≤4*w+3
  · exact bank_bound P pc 190 (bank w 0) w time B m no first (s.ctrl.bankPtr 0 (by decide))
      s.ctrl.width (by dsimp[bank];omega) room0 s.safe j early z hz
  · have law:=bank_law P pc 190 (bank w 0) w time m no first (s.ctrl.bankPtr 0 (by decide)) s.ctrl.width (by dsimp[bank];omega)
    rw[show j=(4*w+3)+(j-(4*w+3)) by omega,segments,law]at hz
    obtain ⟨u,hu,uz⟩:=(PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨a,_,au⟩:=(PMF.mem_support_map_iff ..).mp hu
    subst u
    have su:=(ready_sample n y w t f B pc time 0 m a (by decide) s).1
    have final:=bank_bound P (pc+6) 191 (bank w 1) w (time+(4*w+3)) B _ no last
      (su.ctrl.bankPtr 1 (by decide)) su.ctrl.width (by dsimp[bank];omega) room1 su.safe
      (j-(4*w+3)) (by omega) z
    apply final
    simpa only[sample,SEFFairWord.result,live,Nat.add_assoc,show 2+(4*w+1)=4*w+3 by omega]using uz
end ANTLocal.Ch15.SEFProposal
end
