/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorStep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSafeAppend
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorStages
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM
open SEFProduct SEFProposal SEFCheckpoints
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open SEFFairWord (live)
attribute [local instance] Classical.propDecidable
theorem firstStage_safe {P : Program} {pc n y w t B : ℕ} {ref : Memory} {s : State} (ins : Installed P pc)
    (no : NoOracle P) (hn : 0<n) (hw : 0<w) (space : 2*n ≤ 2^w) (cap : flags t y w+rowCount y ≤ B)
    (ctx : Cursor pc t n y w B 0 [] ref s) :
    ∃ att : Attempt P (PMF.uniformOfFintype (Fin (2^w) × Fin (2^w))) s, SafeAttempt att B ∧ ∀x,
      (att.finish x).time≤s.time+phaseCost true w y ∧
      (if x∈firstGood w n y then Holding (fixed pc) t n y w B x.2.val [x.1.val] ref (att.finish x)
        else Cursor pc t n y w B 0 [] ref (att.finish x)) := by
  have start:=asLive ctx.active ctx.address
  have obs:=firstCheckpoint_safe P pc s.time (write pc) pc n y w t (eAddr t y 0) B s.core.memory no ins.first ctx.ready hn hw space
  rw [←start] at obs
  obtain ⟨att,safety,evidence⟩:=obs
  have nonempty : 0<rowCount y:=by dsimp [rowCount];omega
  obtain ⟨checkpoint,cs,g⟩:=appendCheckpoint_safe (H:=[]) (ref:=ref) ins nonempty
    (fun x:Fin (2^w) × Fin (2^w)=> ⟨ctx.active,ctx.address,ctx.ready,ctx.counters,history_nil _ _ _ _ x.2.val _,ctx.slots⟩)
    (fun x=>x.1.isLt) cap att safety evidence
  refine ⟨checkpoint,cs,fun x=>⟨by simpa [phaseCost,Nat.add_assoc] using (g x).1,?_⟩⟩
  have f:1<rowCount y:=by dsimp [rowCount];omega
  by_cases ok : acceptPair x.1.val x.2.val n y
  · have pass:=(g x).2.2
    simp only [ok,if_true,List.length_nil,zero_add,f,List.nil_append] at pass
    simpa [Holding,firstGood,ok] using And.intro pass (g x).2.1
  · have miss:=(g x).2.2
    simp only [ok,if_false] at miss
    simp only [firstGood,Set.mem_setOf_eq,ok,if_false]
    exact ⟨miss.active,miss.address,miss.ready,miss.counters,history_nil ..,miss.slots⟩

theorem fixedStage_safe {P : Program} {pc n y w t B d : ℕ} {H:List ℕ} {ref:Memory} {s : State} (ins : Installed P pc)
    (no : NoOracle P) (hn : 0<n) (hw : 0<w) (space : 2*n ≤ 2^w) (fit : d<2^w)
    (cap : flags t y w+rowCount y ≤ B) (fresh : H.length<rowCount y)
    (ctx : Holding (fixed pc) t n y w B d H ref s) :
    ∃ att : Attempt P (PMF.uniformOfFintype (Fin (2^w))) s, SafeAttempt att B ∧ ∀x,
      (att.finish x).time≤s.time+phaseCost false w y ∧
      (if x∈fixedGood w n y d then Holding (if H.length+1<rowCount y then fixed pc else done pc) t n y w B d
        (H++[x.val]) ref (att.finish x) else Holding (fixed pc) t n y w B d H ref (att.finish x)) := by
  have start:=asLive ctx.1.active ctx.1.address
  have obs:=fixedCheckpoint_safe P (fixed pc) s.time (write pc) (fixed pc) n y w t (eAddr t y H.length) B d s.core.memory
    no ins.next ctx.1.ready ctx.2 fit hn hw space
  rw [←start] at obs
  obtain ⟨att,safety,evidence⟩:=obs
  obtain ⟨checkpoint,cs,g⟩:=appendCheckpoint_safe ins fresh (fun _ : Fin (2^w)=>ctx.1) (fun x=>x.isLt) cap att safety evidence
  refine ⟨checkpoint,cs,fun x=>⟨by simpa [phaseCost,Nat.add_assoc] using (g x).1,?_⟩⟩
  by_cases ok : acceptPair x.val d n y
  all_goals simpa [Holding,fixedGood,ok] using And.intro (g x).2.2 (g x).2.1

end ANTLocal.Ch15.SEFCollection
end
