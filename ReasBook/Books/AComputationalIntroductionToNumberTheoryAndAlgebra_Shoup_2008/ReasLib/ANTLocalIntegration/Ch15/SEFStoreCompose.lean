/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRoomBound
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal.RandomIntRAM SEFProposal SEFCheckpoints
open SEFFairWord (live)
open ANT.Ch4.TwoSquaresMachine.Timing (runSegment_of_projection)
abbrev storeConstant:ℕ:=1000000000000

private theorem early_bound {l tm M:ℕ} (small:M ≤ 4000*(l+1)):
    M*(tm+1) ≤ storeConstant*(l+tm+1)^4:=by
  calc _ ≤ 4000*(l+1)*(tm+1):=Nat.mul_le_mul_right _ small
       _ ≤ _:=by unfold storeConstant;ring_nf;omega
private theorem late_bound {l y tm cut M B:ℕ} (small:M ≤ 4000*(l+1)) (time:cut≤tm) (paid:y≤M*(cut+1))
    (memory:B ≤ 20000*(l+y+1)^2):B ≤ storeConstant*(l+tm+1)^4:=by
  have yp:y ≤ 4000*(l+1)*(tm+1):=paid.trans (Nat.mul_le_mul small (by omega))
  have wide:l+y+1 ≤ 4001*(l+tm+1)^2:=by
    calc _ ≤ l+4000*(l+1)*(tm+1)+1:=by omega
         _ ≤ _:=by ring_nf;omega
  calc B ≤ 20000*(l+y+1)^2:=memory
       _ ≤ 20000*(4001*(l+tm+1)^2)^2:=by gcongr
       _ ≤ _:=by unfold storeConstant;ring_nf;omega

private theorem earlier {P:ANTLocal.IntRAM.Program} {s z:ANTLocal.IntRAM.State} {j k:ℕ}
    (h:ANTLocal.IntRAM.run P s (j+k)=some z):∃a,ANTLocal.IntRAM.run P s j=some a:=by
  induction k generalizing z with
  | zero=>exact ⟨z,h⟩
  | succ k ih=>
    rw [Nat.add_succ,ANTLocal.IntRAM.run] at h
    cases p:ANTLocal.IntRAM.run P s (j+k) with
    | none=>simp [p] at h
    | some a=>exact ih p

theorem store_from_phases {n y M B fuel cut pc:ℕ} (hn:0<n) (ref:ANTLocal.IntRAM.Memory)
    (cap:B=room n y)
    (small:M ≤ 4000*((ANTLocal.IntRAM.serialize [(n:ℤ),(y:ℤ)]).length+1))
    (P:Program) (cf:cut≤fuel) (prop:∀ (t:ℕ) (s:State),s∈(runSegment P (live pc ref fuel) t).support→fuel≤s.time)
    (path:ANTLocal.IntRAM.run (deterministicCode P) ⟨0,ANTLocal.IntRAM.inputMemory [(n:ℤ),(y:ℤ)]⟩ fuel=some ⟨pc,ref⟩)
    (front:∀ j≤cut,∀a,ANTLocal.IntRAM.run (deterministicCode P) ⟨0,ANTLocal.IntRAM.inputMemory [(n:ℤ),(y:ℤ)]⟩ j=some a→
      ANT.Ch4.AdaptiveDivision.StoreSafety.StoreBound (M*(j+1)) a.memory)
    (middle:∀ j≤fuel,∀a,ANTLocal.IntRAM.run (deterministicCode P) ⟨0,ANTLocal.IntRAM.inputMemory [(n:ℤ),(y:ℤ)]⟩ j=some a→
      ANT.Ch4.AdaptiveDivision.StoreSafety.StoreBound B a.memory)
    (paid:y≤M*(cut+1))
    (tail:∀ t,∀s∈(runSegment P (live pc ref fuel) t).support,ANT.Ch4.AdaptiveDivision.StoreSafety.StoreBound B s.core.memory):
    StoreBound P noOracles [(n:ℤ),(y:ℤ)] storeConstant 4:=by
  intro j s reach i
  let input:List ℤ:=[(n:ℤ),(y:ℤ)]
  let l:=(ANTLocal.IntRAM.serialize input).length
  have static:B ≤ 20000*(l+y+1)^2:=cap.trans_le (room_bound n y hn)
  have raw (a:ℕ):runSegment P (initial input) a=run P noOracles input a:=by
    induction a with | zero=>rfl | succ a ih=>rw [runSegment,run,ih]
  change s∈(run P noOracles input j).support at reach
  rw [←raw] at reach
  by_cases first:j≤fuel
  · obtain ⟨a,step⟩:=earlier (j:=j) (k:=fuel-j) (by simpa only [Nat.add_sub_of_le first] using path)
    have pt:runSegment P (initial input) j=PMF.pure ⟨a,.running,j⟩:=by
      simpa only [input,initial,Nat.zero_add] using runSegment_of_projection P _ _ 0 j step
    rw [pt,PMF.mem_support_pure_iff] at reach
    subst s
    by_cases before:j≤cut
    · exact (front j before a step i).trans (early_bound small)
    · exact (middle j first a step i).trans (late_bound (tm:=j) small (by omega) paid static)
  · have point:runSegment P (initial input) fuel=PMF.pure (live pc ref fuel):=by
      simpa only [input,initial,live,Nat.zero_add] using runSegment_of_projection P _ _ 0 fuel path
    rw [show j=fuel+(j-fuel) by omega,segments,point,PMF.pure_bind] at reach
    exact (tail _ _ reach i).trans (late_bound small (cf.trans (prop _ _ reach)) paid static)

end ANTLocal.Ch15.SEFMachine
