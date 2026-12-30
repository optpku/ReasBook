/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramedQueue

/-! The framed and guarded loops agree on every serialized queue, even
when an insufficient clock or an unsuccessful visit makes the loop fail. -/
namespace FlatnessBits.FramedAgreement
open BranchTape LiftPath ResidualStorage

theorem agreement (k : ℕ) (ticks : Bits) (rs : Queue k) :
    (FramedQueue.process k ticks (encode rs)).map Prod.fst =
      (QueueGuard.loop k ticks (encode rs)).map Prod.fst := by
  induction hj : CounterBits.value ticks using Nat.strong_induction_on generalizing ticks rs with
  | h j ih =>
    obtain ⟨p, hp⟩ := QueueWire.uniform k ticks.length
    cases rs with
    | nil =>
      obtain ⟨g, hg, _⟩ := QueueWire.finish (ticks := ticks) hp rfl
      change (FramedQueue.process k ticks []).map Prod.fst = (QueueGuard.loop k ticks []).map Prod.fst
      rw [FramedQueue.empty hg, QueueGuard.nil]
      rfl
    | cons r rs =>
      have hn : encode (r :: rs) ≠ [] := nonempty r (encode rs)
      rw [QueueGuard.visit _ _ _ hn]
      by_cases hz : CounterBits.value ticks = 0
      · rw [FramedQueue.exhausted hz hn, QueueDebit.result, CounterBits.zero.mpr hz]
        rfl
      obtain ⟨_, hc⟩ := QueueDebit.certified
      obtain ⟨ys, d, hd, hv, _⟩ := hc ticks (Nat.pos_of_ne_zero hz)
      obtain ⟨i, hi, _⟩ := QueueInput.head r rs
      obtain ⟨g, hg, _⟩ := QueueWire.pending hp rfl hd r (encode rs)
      change QueueWire.resume k ticks (encode (r :: rs)) = _ at hg
      rw [FramedQueue.process, hv, FramedQueue.loop, hg, hd, hi]
      cases he : ResidualAnswer.visit r with
      | none => simp [he]
      | some v =>
        obtain ⟨y, t⟩ := v
        cases y with
        | found z => simp [he]
        | next ts =>
          have hh := ih (CounterBits.value ys) (by omega) ys (ts ++ rs) rfl
          simp only [he, Option.bind_eq_bind, Option.bind_some, QueueOutput.stored]
          unfold FramedQueue.process at hh
          cases hl : FramedQueue.loop k (CounterBits.value ys) ys (encode (ts ++ rs)) <;>
            cases hr : QueueGuard.loop k ys (encode (ts ++ rs)) <;> rw [hl, hr] at hh
          · rfl
          · cases hh
          · cases hh
          · exact hh

end FlatnessBits.FramedAgreement
