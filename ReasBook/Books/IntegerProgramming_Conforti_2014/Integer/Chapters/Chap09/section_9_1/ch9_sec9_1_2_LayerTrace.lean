/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerTrail

namespace FlatnessBits.LayerTrace
open BranchTape LiftPath LayerMove LayerForest LayerTrail
open FrontierFinish (region)
open ResidualStorage (encode)
open FrameGate (Valid)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

/-- Exact residual charge including the tag, the transfer, and the
final output copy. On exhaustion only the four gate steps remain. -/
inductive Stop : Queue k → Bits → ℕ → Prop
  | empty : Stop [] [true] 4
  | found {r : Residual k} {rs : Queue k} {bs : Bits} {u : ℕ}
      (hl : live (r :: rs)) (hv : serve r rs hl = some (.inl bs, u)) :
      Stop (r :: rs) bs (FrameCursor.cost r + u + 4 * bs.length + 13)

theorem terminal {rs : Queue k} {bs : Bits} {v : ℕ} (h : Stop rs bs v) :
    (bs = [true] ∧ region rs = ∅) ∨
      ∃ z ∈ region rs, bs = TapeReplay.encode (some z) := by
  cases h with
  | empty => exact .inl ⟨rfl, by simp [region]⟩
  | @found r rs _ _ hl hv =>
    obtain ⟨z, hz, hb⟩ := found r rs hl hv
    exact .inr ⟨z, Set.mem_iUnion₂.mpr ⟨r, List.mem_cons_self, hz⟩, hb⟩

theorem actual {t : ℕ} {bs : Bits} {rs : Queue k}
    (hl : live rs) (hs : Separate rs) (h : Valid k (true :: encode rs))
    (he : TransferLoop.loop k (true :: encode rs) h = some (bs, t)) :
    ∃ xs zs v, Trail rs xs zs ∧ Stop zs bs v ∧ t = bill xs + v := by
  induction t using Nat.strong_induction_on generalizing rs with
  | h t ih =>
    cases rs with
    | nil =>
      change TransferLoop.loop k [true] h = _ at he
      rw [LayerEquation.empty] at he
      cases he
      exact ⟨[], [], 4, .nil _, .empty, rfl⟩
    | cons r rs =>
      obtain ⟨y, u, v, hu, ⟨hx, hv⟩, ht⟩ := LayerEquation.cons r rs hl h he
      cases y with
      | inl a =>
        change TransferLoop.loop k (false :: a) hx = _ at hv
        rw [TransferLoop.terminal] at hv
        cases hv
        refine ⟨[], _, _, .nil _, .found hl hu, ?_⟩
        simp only [VisitTransfer.elapsed, bill, List.map_nil, List.sum_nil, List.length_nil] at *
        omega
      | inr a =>
        obtain ⟨zs, hz, hm, ha, _⟩ := continue_queue r rs hl hs hu
        have hq : ∃ hq : Valid k (true :: encode zs),
            TransferLoop.loop k (true :: encode zs) hq = some (bs, v) := by
          rw [← hz]
          exact ⟨hx, hv⟩
        obtain ⟨hq, hw⟩ := hq
        obtain ⟨xs, us, w, hp, hf, eq⟩ := ih v (by omega) hm ha hq hw
        refine ⟨_, _, _, .cons hl hu hz hp, hf, ?_⟩
        rw [bill_cons]
        simp only [Entry.volume, ← hz, List.length_append]
        rw [VisitTransfer.elapsed] at ht
        omega

end FlatnessBits.LayerTrace
