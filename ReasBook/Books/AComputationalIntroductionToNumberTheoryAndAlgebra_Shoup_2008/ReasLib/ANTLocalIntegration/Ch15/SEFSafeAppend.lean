/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorStep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSafeRecord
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
private theorem safe_reservation {t n y w i B m z} (s : Ready n y w t (eAddr t y i) B m) (fit : i<rowCount y)
    (frame : Saved w y (eAddr t y i) m z) : Reserved t y w m z := by
  intro j hj
  have cap:=s.tab.aboveF
  have rg:=e_before_root fit t
  have rm : roots t y≤flags t y w := by dsimp [flags,matrix];omega
  rcases hj with ⟨lo,hi⟩|above
  · exact frame j (.inl ⟨by omega,hi⟩) (.inl (by dsimp [binaryStop] at cap;omega))
  · exact frame j (.inr (by omega)) (.inr (by change eAddr t y i+columns y ≤ j;omega))

/-- Extend one observed proposal by the real archiving instructions exactly
on acceptance. On rejection the original archive remains available for
retry, while on success the cursor denotes one additional source row. -/
theorem appendCheckpoint_safe {X : Type*} {P : Program} {p : PMF X} {pc entry n y w t B L : ℕ} {s : State}
    {H : List ℕ} {ref : Memory} {left right : X→ℕ} (code : Installed P pc) (fresh : H.length<rowCount y)
    (context : ∀ x, Cursor entry t n y w B (right x) H ref s)
    (fit : ∀ x, left x<2^w) (cap : flags t y w+rowCount y≤B)
    (att : SEFCheckpoints.Attempt P p s) (safety:SEFCheckpoints.SafeAttempt att B)
    (out : ∀x,TrialEvidence s (att.finish x) (write pc) entry n y w t (eAddr t y H.length) B (left x) (right x) L) :
    ∃ next : SEFCheckpoints.Attempt P p s, SEFCheckpoints.SafeAttempt next B ∧ ∀x,
      (next.finish x).time≤s.time+L+writeCost y w ∧
      CRT.BitRAM.NaturalWord (next.finish x).core.memory (bank w 1) (2*w) (right x) ∧
      (if acceptPair (left x) (right x) n y
       then Cursor (if H.length+1<rowCount y then fixed pc else done pc) t n y w B (right x) (H++[left x]) ref (next.finish x)
       else Cursor entry t n y w B (right x) H ref (next.finish x)) := by
  have segment (x : X) : ∃ e, ∃ z,
    runSegment P (att.finish x) e=PMF.pure z ∧
    (∀j≤e,∀u∈(runSegment P (att.finish x) j).support,StoreBound B u.core.memory) ∧ z.time≤s.time+L+writeCost y w ∧
    CRT.BitRAM.NaturalWord z.core.memory (bank w 1) (2*w) (right x) ∧
    (if acceptPair (left x) (right x) n y then
      Cursor (if H.length+1<rowCount y then fixed pc else done pc) t n y w B (right x) (H++[left x]) ref z
     else Cursor entry t n y w B (right x) H ref z) := by
    have e:=out x
    have c:=context x
    let u:=att.finish x
    have postC := c.counters.afterAttempt c.ready.tab.aboveF e.saved
    have postH := c.history.afterAttempt c.ready.tab.aboveT e.saved
    have postR := safe_reservation c.ready fresh e.saved
    have reserved : Reserved t y w ref u.core.memory := fun j hj=>(postR j hj).trans (c.slots j hj)
    by_cases accepted:acceptPair (left x) (right x) n y
    · have pcNow : u.core.pc=write pc := by simpa [u,accepted] using e.pc
      have beginAt:=asLive e.running pcNow
      obtain ⟨dt,bound,z,trace,ready,count,hist,shift,fr,safeguard⟩:=record_dispatch_safe (tm:=u.time) H u.core.memory
        code e.ready postC postH fresh e.row accepted e.root e.shift (fit x) cap
      refine ⟨dt,_,(congrArg (fun u=>runSegment P u dt) beginAt).trans trace,?_,?_,shift,?_⟩
      · intro j hj z hz
        apply safeguard j hj z
        rw [←beginAt]
        exact hz
      · change u.time+dt≤_
        have limit : u.time≤s.time+L:=e.clock
        change dt≤writeCost y w at bound;omega
      · rw [if_pos accepted]
        exact ⟨rfl,rfl,by simpa only [live,List.length_append,List.length_singleton] using ready,
          by simpa only [live,List.length_append,List.length_singleton] using count,hist,
          fun j hj=>(fr j hj).trans (reserved j hj)⟩
    · refine ⟨0,u,rfl,?_,by have le:=e.clock;change (att.finish x).time≤_;omega,e.shift,?_⟩
      · intro j hj z hz
        have eq:j=0:=by omega
        subst j
        simp only[runSegment,PMF.mem_support_pure_iff]at hz
        subst z;exact e.ready.safe
      · rw [if_neg accepted]
        exact ⟨e.running,by simpa [accepted] using e.pc,e.ready,postC,postH,reserved⟩
  choose len z walk safeguard result using segment
  let step : SEFCheckpoints.Attempt P p s := ⟨att.sampleTicks,att.draw,fun x=>att.ticks x+len x,z,att.positive,att.sample,
    fun x=>by rw [segments,att.walk,PMF.pure_bind,walk]⟩
  refine ⟨step,⟨safety.sampling,?_⟩,result⟩
  intro x hx j hj u hu
  by_cases early:j≤att.ticks x
  · exact safety.walking x hx j early u hu
  · rw[show j=att.ticks x+(j-att.ticks x) by omega,segments,att.walk,PMF.pure_bind]at hu
    exact safeguard x (j-att.ticks x) (by change j≤att.ticks x+len x at hj;omega) u hu

end ANTLocal.Ch15.SEFCollection
end
