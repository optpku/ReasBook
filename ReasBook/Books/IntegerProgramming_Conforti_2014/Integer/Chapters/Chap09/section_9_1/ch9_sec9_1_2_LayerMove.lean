/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerVisit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TransferCost

namespace FlatnessBits.LayerMove
open LiftPath BranchTape LayerForest PathCursor
open FrontierFinish (region)
open ResidualStorage (encode)
open MarkerQueue (packet)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

def serve (r : Residual k) (rs : Queue k) (hl : live (r::rs)) :=
  ReturnControl.visit k (view r (encode rs)) ⟨r, encode rs, rfl, hl _ List.mem_cons_self⟩

set_option maxHeartbeats 800000 in
theorem action (r : Residual k) (rs : Queue k) (hl : live (r::rs))
    (hn : (packet _ hl).val ≠ []) :
    TransferLoop.step (packet _ hl) hn =
      (serve r rs hl).map fun a ↦
        (VisitTransfer.word (encode rs) a.1,
         FrameCursor.cost r + a.2 + (2 + VisitTransfer.elapsed (encode rs) a.1)) := by
  have aux : ∀ h : FrameCursor.Prefix k (encode (r::rs)),
      FrameCursor.read k _ h = (view r (encode rs), encode rs, FrameCursor.cost r) :=
    fun h ↦ FrameCursor.exact r (encode rs) h
  unfold TransferLoop.step
  change TransferLoop.move k (FrameCursor.read k (encode (r::rs)) _).1
    (FrameCursor.read k (encode (r::rs)) _).2.1
    (FrameCursor.read k (encode (r::rs)) _).2.2 (FrameCursor.head (packet _ hl) hn) = _
  simp only [aux, TransferLoop.move, VisitTransfer.sent, serve]

/-- A terminal visit produces a point in the current head, even if the
point is found in a zero-dimensional child during the direction scan. -/
theorem found (r : Residual k) (rs : Queue k) (hl : live (r::rs))
    {bs : Bits} {t : ℕ} (hv : serve r rs hl = some (.inl bs, t)) :
    ∃ z ∈ r.image, bs = TapeReplay.encode (some z) := by
  unfold serve at hv
  obtain ⟨_, hu, _⟩ := ReturnControl.paid (ReturnControl.visit_cost _ _) hv
  obtain ⟨_, hw, _⟩ := FrameCursor.paid (FrameCursor.visit_cost _ _) hu
  have hr : MarkerResidual.Active r := hl _ List.mem_cons_self
  rw [PathCursor.visit_eq r _ _ hr] at hw
  obtain ⟨_, hp⟩ := BatchVisit.certified k
  obtain ⟨y, _, hy, hs, _⟩ := hp r (Retained.saved r (encode rs)) hr
  rw [hy] at hw
  cases y with
  | next _ => cases hw
  | found z =>
    cases hw
    exact ⟨z, hs, rfl⟩

theorem continue_queue (r : Residual k) (rs : Queue k) (hl : live (r::rs))
    (hs : Separate (r::rs)) {ys : Bits} {t : ℕ}
    (hv : serve r rs hl = some (.inr ys, t)) :
    ∃ zs : Queue k, ys ++ encode rs = encode zs ∧ live zs ∧
      Separate zs ∧ region zs = region (r::rs) := by
  have hh : FrameCursor.Good k (view r (encode rs)) (encode rs) :=
    ⟨r, rfl, rs, rfl, hl⟩
  have h' := ReturnControl.live_next hh hv
  rw [WireJoin.push_eq, QueueOutput.pushed] at h'
  obtain ⟨zs, hz, ha, he⟩ := LayerVisit.preserves r rs (hl _ List.mem_cons_self)
    (FrameCursor.active hh) hv hs
  obtain ⟨us, hu, hm⟩ := h'
  have e := ResidualStorage.injective k (hz.symm.trans hu)
  subst us
  exact ⟨zs, hz, hm, ha, he⟩

end FlatnessBits.LayerMove
