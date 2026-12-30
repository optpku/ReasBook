/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StreamEntry

/-! Substitute the row-driven reader throughout the queue. The factor
three halves compares executed subtotals, including early returns. -/
namespace FlatnessBits.StreamQueue
open LiftPath BranchTape ResidualStorage
variable {k : ℕ}

def loop (k : ℕ) : ℕ → Bits → Bits → Option (TapeEnd.Answer k × ℕ)
  | 0, _, _ :: _ => none
  | 0, ticks, [] => do
    let (.stop, g) ← StreamEntry.step k ticks [] | none
    return (none, g)
  | j + 1, ticks, xs => do
    let (e, g) ← StreamEntry.step k ticks xs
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
    ∃ g, CursorQueue.process k ticks [] = some (none, g) ∧
      process k ticks [] = some (none, g) := by
  obtain ⟨g, ho, hn⟩ := StreamEntry.terminal k ticks
  refine ⟨g, ?_, ?_⟩
  · unfold CursorQueue.process
    cases CounterBits.value ticks <;> rw [CursorQueue.loop, ho] <;> rfl
  · unfold process
    cases CounterBits.value ticks <;> rw [loop, hn] <;> rfl

theorem replay {ticks rs a t u c v}
    (h : CursorQueue.Trace (k := k) ticks rs a t u c v) :
    ∃ w, process k ticks (encode rs) = some (a, w) ∧ 2 * w ≤ 3 * u := by
  induction h with
  | @empty ticks g _ hn =>
    obtain ⟨w, ho, hw⟩ := empty k ticks
    have he := (Prod.mk.inj (Option.some.inj (ho.symm.trans hn))).2
    exact ⟨w, hw, by omega⟩
  | @hit ticks r rs z g j s bill hp =>
    obtain ⟨w, hw, _, hb⟩ := StreamEntry.success hp bill.new
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    refine ⟨w, ?_, hb⟩
    rw [process, hm, loop, hw]
    rfl
  | @next ticks ys r rs ts a g j s t u c v bill dec _ ih =>
    obtain ⟨w, hw, _, hb⟩ := StreamEntry.success (by omega) bill.new
    obtain ⟨l, hl, hlb⟩ := ih
    refine ⟨w + QueueOutput.debit ts rs + l, ?_, by omega⟩
    unfold process at hl
    rw [process, dec, loop, hw]
    simp only [Option.bind_eq_bind, Option.bind_some, QueueOutput.stored, hl, Option.pure_def]

theorem bound {ticks : Bits} {rs : Queue k} {a : TapeEnd.Answer k} {t : ℕ}
    (h : CursorQueue.process k ticks (encode rs) = some (a, t)) :
    ∃ w, process k ticks (encode rs) = some (a, w) ∧ 2 * w ≤ 3 * t := by
  have hi := (CursorQueue.simulation k ticks rs).proof
  rw [h] at hi
  cases hx : SelectiveQueue.process k ticks (encode rs) with
  | none => rw [hx, CursorQueue.Result] at hi; contradiction
  | some val =>
    obtain ⟨b, u⟩ := val
    rw [hx, CursorQueue.Result] at hi
    obtain ⟨w, c, v, he, ht⟩ := hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact replay ht

private theorem failed {α : Type} {m n : ℕ} {x : Option (α × ℕ)}
    (h : StreamVisit.Aligned m n none x) : x = none := by cases h; rfl

theorem failure (k : ℕ) (ticks : Bits) (rs : Queue k)
    (h : CursorQueue.process k ticks (encode rs) = none) :
    process k ticks (encode rs) = none := by
  induction hj : CounterBits.value ticks using Nat.strong_induction_on generalizing ticks rs with
  | h j ih =>
    cases rs with
    | nil =>
      obtain ⟨_, ho, _⟩ := empty k ticks
      rw [show encode ([] : Queue k) = [] from rfl, ho] at h
      contradiction
    | cons r rs =>
      by_cases hz : CounterBits.value ticks = 0
      · exact exhausted hz (nonempty r (encode rs))
      obtain ⟨_, hc⟩ := QueueDebit.certified
      obtain ⟨ys, d, hd, hv, _⟩ := hc ticks (Nat.pos_of_ne_zero hz)
      rcases CursorQueue.casesOfStep hd r rs with ⟨_, ho⟩ | ⟨y, g, u, s, bill⟩
      · have hp := StreamEntry.paired hd r (encode rs)
        change StreamVisit.Aligned _ _ (CursorEntry.step k ticks (encode (r :: rs)))
          (StreamEntry.step k ticks (encode (r :: rs))) at hp
        rw [ho] at hp
        rw [process, hv, loop, failed hp]
        rfl
      · obtain ⟨w, hw, _⟩ := StreamEntry.success (Nat.pos_of_ne_zero hz) bill.new
        rw [CursorQueue.process, hv, CursorQueue.loop, bill.new] at h
        cases y with
        | found z => simp [QueueDispatch.event] at h
        | next ts =>
          have hi := ih (CounterBits.value ys) (by omega) ys (ts ++ rs)
          simp only [QueueDispatch.event, Option.bind_eq_bind, Option.bind_some,
            QueueOutput.stored] at h
          have hh : CursorQueue.process k ys (encode (ts ++ rs)) = none := by
            unfold CursorQueue.process
            cases ho : CursorQueue.loop k (CounterBits.value ys) ys (encode (ts ++ rs)) with
            | none => rfl
            | some v => simp [ho] at h
          have ht := hi hh rfl
          unfold process at ht
          rw [process, hv, loop, hw]
          simp only [QueueDispatch.event, Option.bind_eq_bind, Option.bind_some,
            QueueOutput.stored, ht, Option.bind_none]

end FlatnessBits.StreamQueue
