/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerMove

namespace FlatnessBits.LayerEquation
open LiftPath BranchTape LayerMove
open ResidualStorage (encode)
open MarkerQueue (packet)
open FrameGate (Valid)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem unfold_loop [D : ReturnControl.Driver] (p : MarkerQueue.Packet k) (hn : p.val ≠ [])
    (h : Valid k (true :: p.val)) (bs : Bits) (t : ℕ)
    (he : @TransferLoop.loop D k (true :: p.val) h = some (bs, t)) :
    ∃ xs u v, @TransferLoop.step D k p hn = some (xs, u) ∧
      (∃ hx : Valid k xs, @TransferLoop.loop D k xs hx = some (bs, v)) ∧ t = 4 + u + v := by
  rw [TransferLoop.loop] at he
  split at he <;> rename_i e <;> rw [FrameGate.busy hn] at e <;> cases e
  split at he <;> rename_i hs
  · cases he
  obtain ⟨⟨_, v⟩, hv, hh⟩ := Option.map_eq_some_iff.mp he
  cases hh
  exact ⟨_, _, v, hs, ⟨_, hv⟩, rfl⟩

theorem empty (h : Valid k [true]) :
    TransferLoop.loop k [true] h = some ([true], 4) := by
  rw [TransferLoop.loop]
  split <;> rename_i e <;> rw [FrameGate.exhausted] at e <;> cases e
  rfl

theorem cons (r : Residual k) (rs : Queue k) (hl : live (r::rs))
    (h : Valid k (true :: encode (r::rs))) {bs : Bits} {t : ℕ}
    (he : TransferLoop.loop k (true :: encode (r::rs)) h = some (bs, t)) :
    ∃ y u v, serve r rs hl = some (y, u) ∧
      (∃ hx : Valid k (VisitTransfer.word (encode rs) y),
        TransferLoop.loop k (VisitTransfer.word (encode rs) y) hx = some (bs, v)) ∧
      t = 4 + (FrameCursor.cost r + u + (2 + VisitTransfer.elapsed (encode rs) y)) + v := by
  have hn : (packet _ hl).val ≠ [] := ResidualStorage.nonempty r (encode rs)
  obtain ⟨xs, w, v, hw, hv, ht⟩ := unfold_loop (packet _ hl) hn h bs t he
  rw [action] at hw
  obtain ⟨⟨y, u⟩, hu, hh⟩ := Option.map_eq_some_iff.mp hw
  cases hh
  exact ⟨y, u, v, hu, hv, ht⟩

end FlatnessBits.LayerEquation
