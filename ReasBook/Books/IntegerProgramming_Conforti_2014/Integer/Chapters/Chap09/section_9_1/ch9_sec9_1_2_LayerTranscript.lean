/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerStartTrace
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerCheckpoint

namespace FlatnessBits.LayerTranscript
open BranchTape LiftPath LayerForest LayerTrail LayerStartTrace LayerCheckpoint
open FrontierFinish (region)
variable {k : ℕ}

def history (rs : Queue k) (xs : List (Entry k)) := rs :: xs.map Entry.queue

theorem sound {rs : Queue k} {xs : List (Entry k)} {bs : Bits} {v : ℕ}
    (h : After rs xs bs v) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready) :
    Common (region rs) (history rs xs) ∧
    ((bs = [true] ∧ region rs = ∅) ∨ ∃ z ∈ region rs, bs = TapeReplay.encode (some z)) ∧
    bill xs < v := by
  cases h with
  | leaf he hz =>
    refine ⟨?_, .inr hz, ?_⟩
    · intro s hm
      have e : s = rs := by simpa [history] using hm
      subst s
      exact ⟨hs, rfl, hr⟩
    · simp [bill]
  | queued he hl hp hf =>
    obtain ⟨⟨_, _, hz⟩, hall⟩ := LayerTrail.stable hp hl hs
    have ha := LayerTrace.terminal hf
    rw [hz] at ha
    refine ⟨?_, ha, by omega⟩
    intro s hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hs, rfl, hr⟩
    obtain ⟨a, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hv, hu, hw⟩ := hall a hx
    exact ⟨hu, hw, fun r h ↦ (hv r h).1⟩

theorem outcome {rs : Queue k} {xs : List (Entry k)} {z : TapeEnd.Answer k} {v : ℕ}
    (h : After rs xs (TapeReplay.encode z) v) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready) :
    match z with
    | none => region rs = ∅
    | some x => x ∈ region rs := by
  have e := (sound h hs hr).2.1
  cases z with
  | none =>
    rcases e with h | ⟨x, _, ex⟩
    · exact h.2
    · cases ex
  | some x =>
    rcases e with ⟨he, _⟩ | ⟨y, hy, ey⟩
    · cases he
    · have ex : x = y := vector_injective (List.cons.inj ey).2
      exact ex.symm ▸ hy

theorem space {rs : Queue k} {xs : List (Entry k)} {bs : Bits} {v : ℕ}
    (h : After rs xs bs v) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready) :
    (history rs xs).length + ((history rs xs).map storage).sum ≤ storage rs + v := by
  have hv := (sound h hs hr).2.2
  have hu := aggregate xs
  simp only [history, List.length_cons, List.length_map, List.map_cons,
    List.map_map, Function.comp_def, List.sum_cons]
  omega

end FlatnessBits.LayerTranscript
