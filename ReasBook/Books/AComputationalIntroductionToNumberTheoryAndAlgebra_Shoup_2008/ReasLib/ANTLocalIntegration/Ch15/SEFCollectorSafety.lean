/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSafeStages
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFValidCollection
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal.RandomIntRAM
open ANTLocal.IntRAM (Memory)
open SEFCheckpoints
open ANT.Ch4.AdaptiveDivision.StoreSafety (StoreBound)
attribute [local instance] Classical.propDecidable

theorem fixed_forever_safe {P:Program} {pc t n y w B d:ℕ} {ref:Memory}
    (env:Inputs P pc t n y w B) (fit:d<2^w)
    (exit:∀H:List ℕ,H.length=rowCount y→GoodRows n y d H→∀s,
      Holding (done pc) t n y w B d H ref s→ForeverSafe P B s):
    ∀H:List ℕ,H.length<rowCount y→GoodRows n y d H→∀s,
      Holding (fixed pc) t n y w B d H ref s→ForeverSafe P B s:=by
  have all (fuel:ℕ):∀H:List ℕ,H.length<rowCount y→GoodRows n y d H→∀s,
      Holding (fixed pc) t n y w B d H ref s→∀z∈(runSegment P s fuel).support,StoreBound B z.core.memory:=by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih=>
      intro H fresh good s hs
      obtain ⟨att,safe,result⟩:=fixedStage_safe env.ins env.no env.pos env.width env.space fit env.cap fresh hs
      apply attempt_safe_of_shorter att safe fuel
      intro k hk a ha z hz
      have next:=(result a).2
      by_cases accepted:a∈fixedGood w n y d
      · rw[if_pos accepted]at next
        have rows:=append_good good accepted
        by_cases more:H.length+1<rowCount y
        · rw[if_pos more]at next
          exact ih k hk (H++[a.val]) (by simpa only[List.length_append,List.length_singleton]using more) rows _ next z hz
        · rw[if_neg more]at next
          exact exit (H++[a.val]) (by simp only[List.length_append,List.length_singleton];omega) rows _ next k z hz
      · rw[if_neg accepted]at next
        exact ih k hk H fresh good _ next z hz
  intro H fresh good s hs fuel z hz
  exact all fuel H fresh good s hs z hz

theorem collector_forever_safe {P:Program} {pc t n y w B:ℕ} {ref:Memory}
    (env:Inputs P pc t n y w B)
    (exit:∀d H,H.length=rowCount y→GoodRows n y d H→∀s,
      Holding (done pc) t n y w B d H ref s→ForeverSafe P B s):
    ∀s,Cursor pc t n y w B 0 [] ref s→ForeverSafe P B s:=by
  have all (fuel:ℕ):∀s,Cursor pc t n y w B 0 [] ref s→
      ∀z∈(runSegment P s fuel).support,StoreBound B z.core.memory:=by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih=>
      intro s hs
      obtain ⟨att,safe,result⟩:=firstStage_safe env.ins env.no env.pos env.width env.space env.cap hs
      apply attempt_safe_of_shorter att safe fuel
      intro k hk a ha z hz
      have next:=(result a).2
      by_cases accepted:a∈firstGood w n y
      · rw[if_pos accepted]at next
        have good:GoodRows n y a.2.val [a.1.val]:=by
          intro b hb;obtain rfl:=List.mem_singleton.mp hb;exact accepted
        exact fixed_forever_safe env a.2.isLt (exit a.2.val) [a.1.val]
          (by dsimp[rowCount];omega) good _ next k z hz
      · rw[if_neg accepted]at next
        exact ih k hk _ next z hz
  intro s hs fuel z hz
  exact all fuel s hs z hz
end ANTLocal.Ch15.SEFCollection
end
