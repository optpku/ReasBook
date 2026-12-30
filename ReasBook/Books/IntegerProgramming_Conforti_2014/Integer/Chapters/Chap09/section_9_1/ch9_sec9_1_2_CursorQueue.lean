/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CursorEntry

/-! Queue execution with a bounded dimension reader. Compare every live
transition, including its saved suffix cost, with the selective loop. -/
namespace FlatnessBits.CursorQueue
open LiftPath BranchTape ResidualStorage
open QueueCursor (charge)

def loop (k : ℕ) : ℕ → Bits → Bits → Option (TapeEnd.Answer k × ℕ)
  | 0, _, _ :: _ => none
  | 0, ticks, [] => do
    let (.stop, g) ← CursorEntry.step k ticks [] | none
    return (none, g)
  | j + 1, ticks, xs => do
    let (e, g) ← CursorEntry.step k ticks xs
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
    ∃ g, SelectiveQueue.process k ticks [] = some (none, g) ∧
      process k ticks [] = some (none, g) := by
  obtain ⟨g, ho, hn⟩ := CursorEntry.terminal k ticks
  refine ⟨g, ?_, ?_⟩
  · unfold SelectiveQueue.process
    cases CounterBits.value ticks <;> rw [SelectiveQueue.loop, ho] <;> rfl
  · unfold process
    cases CounterBits.value ticks <;> rw [loop, hn] <;> rfl

variable {k : ℕ}

/-- One successful visit, with both computations on the same input.
The avoided work on directions includes the actual path parser trace. -/
structure Bill (ticks : Bits) (r : Residual k) (rs : Queue k) (e : QueueDispatch.Event k)
    (g j s : ℕ) : Prop where
  old : SelectiveEntry.step k ticks (encode (r :: rs)) = some (e, g)
  new : CursorEntry.step k ticks (encode (r :: rs)) = some (e, j)
  balance : j + s = g + charge r.s.n
  saved : s = 0 ∨ ∃ l, ResidualPath.parse r.s.n k (QueueLayout.suffixOf r (encode rs)) =
      some (r.path, ResidualFrame.pack r.ellipsoid ++ encode rs, l) ∧
      s = l + (3 * r.ellipsoid.elim 0 List.length + 4)

/-- Original and new totals, accumulated control steps and avoided work.
An early hit has no further charge. An empty queue has a terminal read. -/
inductive Trace : Bits → Queue k → TapeEnd.Answer k → ℕ → ℕ → ℕ → ℕ → Prop
  | empty {ticks g} (ho : SelectiveQueue.process k ticks [] = some (none, g))
      (hn : process k ticks [] = some (none, g)) :
      Trace ticks [] none g g 0 0
  | hit {ticks r rs z g j s} (h : Bill ticks r rs (.found z) g j s)
      (pos : 0 < CounterBits.value ticks) :
      Trace ticks (r :: rs) (some z) g j (charge r.s.n) s
  | next {ticks ys r rs ts a g j s t u c v}
      (h : Bill ticks r rs (.next ys ts (encode rs)) g j s)
      (dec : CounterBits.value ticks = CounterBits.value ys + 1)
      (cont : Trace ys (ts ++ rs) a t u c v) :
      Trace ticks (r :: rs) a (g + QueueOutput.debit ts rs + t)
        (j + QueueOutput.debit ts rs + u) (charge r.s.n + c) (s + v)

theorem balance {ticks rs a t u c v} (h : Trace (k := k) ticks rs a t u c v) :
    u + v = t + c ∧ c ≤ CounterBits.value ticks * charge k := by
  induction h with
  | empty => simp
  | @hit ticks r rs z g j s hb hp =>
    exact ⟨hb.balance, (QueueCursor.bounded r).trans (Nat.le_mul_of_pos_left _ hp)⟩
  | @next ticks ys r rs ts a g j s t u c v hb dec cont ih =>
    rw [dec, Nat.succ_mul]
    have he := hb.balance
    have hl := QueueCursor.bounded r
    omega

def Result (ticks : Bits) (rs : Queue k) (src dst : Option (TapeEnd.Answer k × ℕ)) : Prop :=
  match src with
  | none => dst = none
  | some (a, t) => ∃ u c v, dst = some (a, u) ∧ Trace ticks rs a t u c v

structure Sim (ticks : Bits) (rs : Queue k) (src dst : Option (TapeEnd.Answer k × ℕ)) : Prop where
  proof : Result ticks rs src dst

private def addStore (n : ℕ) (o : Option (TapeEnd.Answer k × ℕ)) := do
  let (a, t) ← o
  return (a, n + t)

private theorem combine {ticks ys : Bits} {r : Residual k} {rs ts : Queue k}
    {g j s : ℕ} {x y : Option (TapeEnd.Answer k × ℕ)}
    (bill : Bill ticks r rs (.next ys ts (encode rs)) g j s)
    (hv : CounterBits.value ticks = CounterBits.value ys + 1)
    (h : Sim ys (ts ++ rs) x y) :
    Sim ticks (r :: rs) (addStore (g + QueueOutput.debit ts rs) x)
      (addStore (j + QueueOutput.debit ts rs) y) := by
  obtain ⟨h⟩ := h
  constructor
  cases x with
  | none =>
    change y = none at h
    subst y
    rfl
  | some b =>
    obtain ⟨a, t⟩ := b
    rw [Result] at h
    obtain ⟨u, c, v, hu, ht⟩ := h
    subst y
    exact ⟨j + QueueOutput.debit ts rs + u, charge r.s.n + c, s + v, rfl, .next bill hv ht⟩

theorem casesOfStep {ticks ys : Bits} {d : ℕ}
    (hd : QueueDebit.debit ticks = some (ys, d)) (r : Residual k) (rs : Queue k) :
    (SelectiveEntry.step k ticks (encode (r :: rs)) = none ∧
      CursorEntry.step k ticks (encode (r :: rs)) = none) ∨
    ∃ y g j s, Bill ticks r rs (QueueDispatch.event ys (encode rs) y) g j s := by
  have h := CursorEntry.account hd r (encode rs)
  dsimp only at h
  cases he : ResidualAnswer.visit r with
  | none =>
    rw [he] at h
    exact Or.inl h
  | some a =>
    obtain ⟨y, w⟩ := a
    rw [he] at h
    obtain ⟨g, j, s, ho, hn, hb, hs⟩ := h
    exact Or.inr ⟨y, g, j, s, ho, hn, hb, hs⟩

private theorem transitions {ticks ys : Bits} {r : Residual k} {rs ts : Queue k}
    {g j s : ℕ} (bill : Bill ticks r rs (.next ys ts (encode rs)) g j s)
    (hv : CounterBits.value ticks = CounterBits.value ys + 1) :
    SelectiveQueue.process k ticks (encode (r :: rs)) =
      addStore (g + QueueOutput.debit ts rs) (SelectiveQueue.process k ys (encode (ts ++ rs))) ∧
    process k ticks (encode (r :: rs)) =
      addStore (j + QueueOutput.debit ts rs) (process k ys (encode (ts ++ rs))) := by
  constructor
  · rw [SelectiveQueue.process, hv, SelectiveQueue.loop, bill.old]
    simp only [Option.bind_eq_bind, Option.bind_some, QueueOutput.stored, addStore,
      SelectiveQueue.process]
  · rw [process, hv, loop, bill.new]
    simp only [Option.bind_eq_bind, Option.bind_some, QueueOutput.stored, addStore, process]

theorem simulation (k : ℕ) (ticks : Bits) (rs : Queue k) :
    Sim ticks rs (SelectiveQueue.process k ticks (encode rs)) (process k ticks (encode rs)) := by
  induction hj : CounterBits.value ticks using Nat.strong_induction_on generalizing ticks rs with
  | h j ih =>
    cases rs with
    | nil =>
      obtain ⟨g, ho, hn⟩ := empty k ticks
      rw [show encode ([] : Queue k) = [] from rfl, ho, hn]
      constructor
      rw [Result]
      exact ⟨g, 0, 0, rfl, .empty ho hn⟩
    | cons r rs =>
      have ne : encode (r :: rs) ≠ [] := nonempty r (encode rs)
      by_cases hz : CounterBits.value ticks = 0
      · rw [SelectiveQueue.exhausted hz ne, exhausted hz ne]
        exact ⟨rfl⟩
      obtain ⟨_, hc⟩ := QueueDebit.certified
      obtain ⟨ys, d, hd, hv, _⟩ := hc ticks (Nat.pos_of_ne_zero hz)
      rcases casesOfStep hd r rs with ⟨ho, hn⟩ | ⟨y, g, u, s, bill⟩
      · rw [SelectiveQueue.process, process, hv, SelectiveQueue.loop, loop, ho, hn]
        exact ⟨rfl⟩
      · cases y with
        | found z =>
          rw [SelectiveQueue.process, process, hv, SelectiveQueue.loop, loop]
          simp only [bill.old, bill.new, QueueDispatch.event, Option.bind_eq_bind,
            Option.bind_some, Option.pure_def]
          constructor
          rw [Result]
          exact ⟨u, charge r.s.n, s, rfl, .hit bill (Nat.pos_of_ne_zero hz)⟩
        | next ts =>
          have hi := ih (CounterBits.value ys) (by omega) ys (ts ++ rs) rfl
          obtain ⟨ho, hn⟩ := transitions (ts := ts) (ys := ys) bill hv
          rw [ho, hn]
          exact combine (ts := ts) (ys := ys) bill hv hi

theorem bound {ticks : Bits} {rs : Queue k} {a : TapeEnd.Answer k} {t : ℕ}
    (h : SelectiveQueue.process k ticks (encode rs) = some (a, t)) :
    ∃ u, process k ticks (encode rs) = some (a, u) ∧
      u ≤ t + CounterBits.value ticks * charge k := by
  have hn := (simulation k ticks rs).proof
  rw [h, Result] at hn
  obtain ⟨u, c, v, hu, ht⟩ := hn
  obtain ⟨hb, hc⟩ := balance ht
  exact ⟨_, hu, by omega⟩

end FlatnessBits.CursorQueue
