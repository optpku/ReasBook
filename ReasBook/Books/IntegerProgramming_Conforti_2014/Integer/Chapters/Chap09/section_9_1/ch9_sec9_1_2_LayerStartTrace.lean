/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerTrace
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSearch

namespace FlatnessBits.LayerStartTrace
open SystemReader BranchTape LiftPath LayerMove LayerForest LayerTrail LayerTrace
open FrontierFinish (region)
open ResidualStorage (encode)
open FrameGate (Valid)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem scan (rs : Queue k) (hr : ∀ r ∈ rs, r.ready)
    {y : Sum Bits Bits} {t : ℕ} (he : ReturnControl.seed rs = some (y, t)) :
    match y with
    | .inl bs => ∃ z ∈ region rs, bs = TapeReplay.encode (some z)
    | .inr ys => ys = encode rs ∧ live rs := by
  obtain ⟨_, hu, _⟩ := ReturnControl.paid (ReturnControl.seed_cost _) he
  obtain ⟨_, hv, _⟩ := FrameCursor.paid (FrameCursor.seed_cost _) hu
  rw [PathCursor.seed_eq] at hv
  obtain ⟨z, _, _, hz, ht, _⟩ := PackedLeaf.certified rs
  obtain ⟨_, hf⟩ := FrontierFinish.certified k
  obtain ⟨_, _, hi, hs, _⟩ := hf rs hr
  rw [hz] at hi
  cases hi
  rw [ht] at hv
  cases hv
  cases z with
  | none => exact ⟨rfl, fun r h ↦ ⟨hr r h, hs r h⟩⟩
  | some z => exact ⟨z, hs, rfl⟩

/-- All charges following the initial reduction. A leaf found on the
first scan needs no recursive queue visit. -/
inductive After : Queue k → List (Entry k) → Bits → ℕ → Prop
  | leaf {rs : Queue k} {bs : Bits} {u : ℕ}
      (he : ReturnControl.seed rs = some (.inl bs, u))
      (hz : ∃ z ∈ region rs, bs = TapeReplay.encode (some z)) :
      After rs [] bs (u + 2 + (2 * bs.length + 3))
  | queued {rs zs : Queue k} {bs : Bits} {xs : List (Entry k)} {u v : ℕ}
      (he : ReturnControl.seed rs = some (.inr (encode rs), u))
      (hl : live rs) (hp : Trail rs xs zs) (hf : Stop zs bs v) :
      After rs xs bs (u + 2 + (bill xs + v))

theorem tail (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    (hs : Separate a.toList) {bs : Bits} {t : ℕ}
    (he : TransferLoop.resume s a ha = some (bs, t)) :
    ∃ xs, After a.toList xs bs t := by
  obtain ⟨_, hr, _⟩ := WireStart.covers s.A s.b a ha
  rw [TransferLoop.resume] at he
  split at he
  · cases he
  rename_i y u hy
  obtain ⟨⟨_, v⟩, hv, eq⟩ := Option.map_eq_some_iff.mp he
  cases eq
  have hi := scan _ hr hy
  cases y with
  | inl ys =>
    change TransferLoop.loop s.n (false :: ys) _ = _ at hv
    rw [TransferLoop.terminal] at hv
    cases hv
    exact ⟨_, .leaf hy hi⟩
  | inr ys =>
    obtain ⟨rfl', hl⟩ : ys = encode a.toList ∧ live a.toList := hi
    subst ys
    obtain ⟨xs, zs, w, hp, hf, ht⟩ := LayerTrace.actual hl hs
      (FrameGate.queue_ok (MarkerQueue.packet _ hl)) hv
    subst v
    exact ⟨_, .queued hy hl hp hf⟩

theorem start (s : Input) (a : Answer s.n) (u : ℕ)
    (hu : DirectInitial.initial s.A s.b s.encode rfl = some (a, u))
    (hs : Separate a.toList) {bs : Bits} {t : ℕ}
    (he : LayerSearch.solve s.n s.encode ⟨s, rfl, le_rfl⟩ = some (bs, t)) :
    ∃ xs v, After a.toList xs bs v ∧ t = MarkerHeader.cost s + (u + v) := by
  unfold LayerSearch.solve at he
  simp only [TransferLoop.solve, DirectHeader.decoded s s.n le_rfl] at he
  obtain ⟨⟨_, w⟩, hw, eq⟩ := Option.map_eq_some_iff.mp he
  cases eq
  rw [TransferLoop.start] at hw
  split at hw <;> rename_i e <;> rw [hu] at e <;> cases e
  obtain ⟨⟨_, v⟩, hv, eq⟩ := Option.map_eq_some_iff.mp hw
  cases eq
  obtain ⟨xs, hx⟩ := tail _ _ _ hs hv
  exact ⟨xs, v, hx, rfl⟩

end FlatnessBits.LayerStartTrace
