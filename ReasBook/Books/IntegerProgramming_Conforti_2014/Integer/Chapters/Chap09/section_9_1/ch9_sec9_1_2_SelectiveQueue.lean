/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SelectiveEntry

/-! The selective loop checks structural exhaustion before any live call.
It charges the location scan on every visit and unpacks the full rational
system only on the direction branch. -/
namespace FlatnessBits.SelectiveQueue
open LiftPath BranchTape ResidualStorage

def loop (k : ℕ) : ℕ → Bits → Bits → Option (TapeEnd.Answer k × ℕ)
  | 0, _, _ :: _ => none
  | 0, ticks, [] => do
    let (.stop, g) ← SelectiveEntry.step k ticks [] | none
    return (none, g)
  | j + 1, ticks, xs => do
    let (e, g) ← SelectiveEntry.step k ticks xs
    match e with
    | .stop => return (none, g)
    | .found z => return (some z, g)
    | .next ys ts tail =>
      let (zs, w) := QueueOutput.store ts tail
      let (a, u) ← loop k j ys zs
      return (a, g + w + u)

def process (k : ℕ) (ticks xs : Bits) := loop k (CounterBits.value ticks) ticks xs

theorem exhausted {k : ℕ} {ticks xs : Bits} (hz : CounterBits.value ticks = 0) (hn : xs ≠ []) :
    process k ticks xs = none := by
  rw [process, hz]
  cases xs with
  | nil => contradiction
  | cons => rfl

theorem empty (k : ℕ) (ticks : Bits) :
    ∃ t, FramedQueue.process k ticks [] = some (none, t + 5) ∧
      process k ticks [] = some (none, t + 4) := by
  obtain ⟨t, ho, hn⟩ := SelectiveEntry.terminal k ticks
  refine ⟨t, FramedQueue.empty ho, ?_⟩
  unfold process
  cases CounterBits.value ticks <;> rw [loop, hn] <;> rfl

def Sim {k : ℕ} (src dst : Option (TapeEnd.Answer k × ℕ)) : Prop :=
  match src with
  | none => dst = none
  | some (a, u) => ∃ t, dst = some (a, t) ∧ t ≤ 2 * u

/-- Each location scan costs less than full reconstruction. Even paying for
both on every direction branch at most doubles the recorded subtotal. -/
theorem simulation (k : ℕ) (ticks : Bits) (rs : Queue k) :
    Sim (FramedQueue.process k ticks (encode rs)) (process k ticks (encode rs)) := by
  induction hj : CounterBits.value ticks using Nat.strong_induction_on generalizing ticks rs with
  | h j ih =>
    cases rs with
    | nil =>
      obtain ⟨t, ho, hn⟩ := empty k ticks
      rw [show encode ([] : Queue k) = [] from rfl, ho, hn, Sim]
      exact ⟨_, rfl, by omega⟩
    | cons r rs =>
      have ne : encode (r :: rs) ≠ [] := nonempty r (encode rs)
      by_cases hz : CounterBits.value ticks = 0
      · rw [FramedQueue.exhausted hz ne, exhausted hz ne, Sim]
      obtain ⟨_, hc⟩ := QueueDebit.certified
      obtain ⟨ys, d, hd, hv, _⟩ := hc ticks (Nat.pos_of_ne_zero hz)
      have hacc := SelectiveEntry.account hd r (encode rs)
      dsimp only at hacc
      obtain ⟨t, u, q, ho, hq, hn⟩ := hacc
      change QueueWire.resume k ticks (encode (r :: rs)) = _ at ho
      rw [FramedQueue.process, process, hv, FramedQueue.loop, loop, ho]
      cases he : ResidualAnswer.visit r with
      | none =>
        rw [he] at hn
        change SelectiveEntry.step k ticks (encode (r :: rs)) = none at hn
        simp [he, hn, Sim]
      | some v =>
        obtain ⟨y, v⟩ := v
        rw [he] at hn
        obtain ⟨f, hf, hs⟩ := hn
        change SelectiveEntry.step k ticks (encode (r :: rs)) = _ at hs
        cases y with
        | found z =>
          simp only [he, hs, QueueDispatch.event, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Sim]
          exact ⟨_, rfl, by omega⟩
        | next ts =>
          have hi := ih (CounterBits.value ys) (by omega) ys (ts ++ rs) rfl
          unfold FramedQueue.process process at hi
          simp only [he, hs, QueueDispatch.event, Option.bind_eq_bind, Option.bind_some, QueueOutput.stored]
          cases hr : FramedQueue.loop k (CounterBits.value ys) ys (encode (ts ++ rs)) with
          | none =>
            rw [hr, Sim] at hi
            change loop _ _ _ _ = none at hi
            rw [hi]
            exact rfl
          | some b =>
            obtain ⟨a, l⟩ := b
            rw [hr, Sim] at hi
            obtain ⟨w, hw, hb⟩ := hi
            rw [hw]
            exact ⟨_, rfl, by omega⟩

theorem bound {k : ℕ} {ticks : Bits} {rs : Queue k} {a : TapeEnd.Answer k} {u : ℕ}
    (h : FramedQueue.process k ticks (encode rs) = some (a, u)) :
    ∃ t, process k ticks (encode rs) = some (a, t) ∧ t ≤ 2 * u := by
  have hn := simulation k ticks rs
  rw [h, Sim] at hn
  exact hn

end FlatnessBits.SelectiveQueue
