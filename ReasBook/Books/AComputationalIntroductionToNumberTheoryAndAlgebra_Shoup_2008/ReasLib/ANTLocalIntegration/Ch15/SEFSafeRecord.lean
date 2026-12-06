/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorStep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSafeCheckpoint
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM
open SEFProduct SEFProposal
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open SEFFairWord (live)
attribute [local instance] Classical.propDecidable
theorem record_dispatch_safe {P : RandomIntRAM.Program} {pc n y w t B a d tm : ℕ} (H : List ℕ) (m : Memory)
    (installed : Installed P pc) (s : Ready n y w t (eAddr t y H.length) B m)
    (ct : Counters t y w H.length m) (old : History t n y w d H m) (fresh : H.length<rowCount y)
    (ar : SEFProposal.AcceptedRow n y a d (eAddr t y H.length) m) (good : acceptPair a d n y)
    (aw : CRT.BitRAM.NaturalWord m (bank w 0) (2*w) a) (dw : CRT.BitRAM.NaturalWord m (bank w 1) (2*w) d)
    (fit : a<2^w) (cap : flags t y w+rowCount y ≤ B) :
    ∃ e ≤ 12+8*columns y+6*rowCount y+(7+6*w)+1, ∃ z,
      RandomIntRAM.runSegment P (live (write pc) m tm) e=PMF.pure (live
        (if H.length+1<rowCount y then fixed pc else done pc) z (tm+e)) ∧
      Ready n y w t (eAddr t y (H.length+1)) B z ∧ Counters t y w (H.length+1) z ∧
      History t n y w d (H++[a]) z ∧ CRT.BitRAM.NaturalWord z (bank w 1) (2*w) d ∧
      (∀ i, (212 ≤ i ∧ i<259 ∨ flags t y w ≤ i) → z i=m i) ∧
      ∀j≤e,∀u∈(RandomIntRAM.runSegment P (live (write pc) m tm) j).support,StoreBound B u.core.memory := by
  obtain ⟨z,body,ready,count,hist,shift,fr⟩:=record_run (RandomIntRAM.deterministicCode P) (write pc) n y w t B a d H m
    installed.record s ct old fresh ar good aw dw fit cap
  have br:=AKS.IntProgram.branch_path installed.branch (m:=z) (congrArg some count.index) (congrArg some count.count) ready.safe
  have next : (if IntRAM.comparison .lt ((H.length+1:ℕ):ℤ) (rowCount y:ℤ) then fixed pc else write pc+36+1)=
      (if H.length+1<rowCount y then fixed pc else done pc) := by
    simp only [IntRAM.comparison,Int.ofNat_lt,decide_eq_true_eq,done,write]
  rw [next] at br
  obtain ⟨e,te,exec,bounded⟩:=boundedPath_trans body br
  exact ⟨e,te,z,runSegment_of_projection P _ _ tm e exec,ready,count,hist,shift,fr,projection_prefix P _ _ tm e exec bounded⟩

end ANTLocal.Ch15.SEFCollection
end
