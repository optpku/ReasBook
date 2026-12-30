/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerHistory

/-! Every cut of an actual run can be resumed on its recorded queue.
The queue cost difference is exact, even on an empty remainder. -/
namespace FlatnessBits.LayerResume
open BranchTape LiftPath LayerMove LayerTrail LayerForest LayerTrace LayerStartTrace
open ResidualStorage (encode)
open FrameGate (Valid)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

def run (rs : Queue k) (h : live rs) :=
  TransferLoop.loop k (true :: encode rs) (FrameGate.queue_ok (MarkerQueue.packet _ h))

theorem advance [D : ReturnControl.Driver] (p : MarkerQueue.Packet k) (hn : p.val ≠ [])
    (h : Valid k (true :: p.val)) {xs : Bits} {u : ℕ}
    (he : @TransferLoop.step D k p hn = some (xs, u)) (hx : Valid k xs) :
    @TransferLoop.loop D k (true :: p.val) h =
      (@TransferLoop.loop D k xs hx).map fun z ↦ (z.1, 4 + u + z.2) := by
  rw [TransferLoop.loop]
  split <;> rename_i e <;> rw [FrameGate.busy hn] at e <;> cases e
  split <;> rename_i ha
  all_goals
    change @TransferLoop.step D k p hn = _ at ha
    rw [he] at ha
    cases ha
  rfl

theorem hit {rs : Queue k} {bs : Bits} {v : ℕ}
    (h : Stop rs bs v) (hl : live rs) : run rs hl = some (bs, v) := by
  cases h with
  | empty => exact LayerEquation.empty _
  | @found r rs bs u _ hv =>
    let p := MarkerQueue.packet _ hl
    have hn : p.val ≠ [] := ResidualStorage.nonempty r (encode rs)
    have e := action r rs hl hn
    rw [hv] at e
    simp only [Option.map_some, VisitTransfer.word, VisitTransfer.elapsed] at e
    have he := advance p hn (FrameGate.queue_ok p) e (FrameGate.terminal_ok k bs)
    rw [TransferLoop.terminal, Option.map_some] at he
    exact he.trans (by simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega)

theorem resume {rs zs : Queue k} {xs : List (Entry k)}
    (h : Trail rs xs zs) (hl : live rs) (hs : Separate rs) (hz : live zs) :
    run rs hl = (run zs hz).map fun z ↦ (z.1, bill xs + z.2) := by
  induction h with
  | nil => simp [bill]
  | @cons r rs us zs xs ys u _ hv he _ ih =>
    obtain ⟨ws, hw, hm, ha, _⟩ := continue_queue _ _ hl hs hv
    have ew := ResidualStorage.injective k (hw.symm.trans he)
    subst ws
    let p := MarkerQueue.packet _ hl
    have hn : p.val ≠ [] := ResidualStorage.nonempty r (encode rs)
    have e := action r rs hl hn
    rw [hv] at e
    simp only [Option.map_some, VisitTransfer.word, VisitTransfer.elapsed] at e
    rw [he] at e
    have eq : run (r :: rs) hl =
        (run us hm).map fun z ↦ (z.1, 4 + (FrameCursor.cost r + u +
          (2 + (2 * (ys.length + (encode rs).length) + 5))) + z.2) :=
      advance p hn (FrameGate.queue_ok p) e (FrameGate.queue_ok (MarkerQueue.packet _ hm))
    rw [eq, ih hm ha hz, Option.map_map, bill_cons]
    simp only [Entry.volume, ← he, List.length_append, Function.comp_def]
    congr 1
    funext w
    exact Prod.ext rfl (by dsimp; omega)

theorem split_at {rs zs : Queue k} {xs ys : List (Entry k)} {bs : Bits} {v : ℕ}
    (h : Trail rs (xs ++ ys) zs) (hl : live rs) (hs : Separate rs) (hf : Stop zs bs v) :
    ∃ us, Trail rs xs us ∧ Trail us ys zs ∧ Stable rs us ∧
      ∃ hm : live us, run us hm = some (bs, bill ys + v) ∧
        run rs hl = some (bs, bill xs + (bill ys + v)) := by
  obtain ⟨us, hp, hq⟩ := cut h
  obtain ⟨hh, _⟩ := LayerTrail.stable hp hl hs
  have hm := hh.1
  have hz := (LayerTrail.stable hq hm hh.2.1).1.1
  have hc := resume hq hm hh.2.1 hz
  rw [hit hf hz, Option.map_some] at hc
  refine ⟨us, hp, hq, hh, hm, hc, ?_⟩
  rw [resume hp hl hs hm, hc]
  rfl

end FlatnessBits.LayerResume
