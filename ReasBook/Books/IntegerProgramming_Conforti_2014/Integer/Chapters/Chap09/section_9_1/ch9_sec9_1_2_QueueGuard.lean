/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualQueue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueEntry

/-! The queue loop uses the integrated entry reader. The standalone
peek program is retained as a reference for the initial four steps
on a nonempty stack and three steps on an empty stack. -/
namespace FlatnessBits.QueueGuard
open LiftPath BranchTape

def code : Program :=
  [.pop false 3 1 2, .push false false 4, .push false true 4,
   .emit true 5, .emit false 5, .halt]

def peek (xs : Bits) : Option (Bool × Bits × ℕ) := do
  let ([empty],rest,t) ← ReadDigits.trace code 4 ⟨0,xs,[],[]⟩ | none
  return (empty,rest,t)

theorem empty : peek [] = some (true,[],3) := by rfl

theorem occupied {xs : Bits} (h : xs ≠ []) : peek xs = some (false,xs,4) := by
  cases xs with
  | nil => contradiction
  | cons b bs => cases b <;> rfl

def loop (k : ℕ) (ticks xs : Bits) : Option (TapeEnd.Answer k × ℕ) :=
  match _hd : QueueEntry.read k ticks xs with
  | none => none
  | some (none, g) => some (none, g)
  | some (some (ys, r, tail), g) => do
    let (y, t) ← ResidualAnswer.visit r
    match y with
    | .found z => return (some z, g + t)
    | .next ts =>
      let (zs, w) := QueueOutput.store ts tail
      let (a, u) ← loop k ys zs
      return (a, g + t + w + u)
termination_by CounterBits.value ticks
decreasing_by exact QueueEntry.decreases _hd

theorem nil (k : ℕ) (ticks : Bits) : loop k ticks [] = some (none,3) := by
  rw [loop, QueueEntry.empty]

theorem visit (k : ℕ) (ticks xs : Bits) (h : xs ≠ []) :
    loop k ticks xs = (do
      let (ys,d) ← QueueDebit.debit ticks
      let (r,tail,i) ← QueueInput.parse k xs
      let (y,t) ← ResidualAnswer.visit r
      match y with
      | .found z => return (some z,4+d+i+t)
      | .next ts =>
        let (zs,w) := QueueOutput.store ts tail
        let (a,u) ← loop k ys zs
        return (a,4+d+i+t+w+u)) := by
  rw [loop, QueueEntry.live _ _ _ h]
  cases hd : QueueDebit.debit ticks with
  | none => rfl
  | some a =>
    obtain ⟨ys, d⟩ := a
    cases hi : QueueInput.parse k xs with
    | none => rfl
    | some b =>
      obtain ⟨r, tail, i⟩ := b
      rfl

private theorem prior (k : ℕ) (ticks xs : Bits) (h : xs ≠ []) :
    ResidualQueue.loop k ticks xs = (do
      let (ys,d) ← QueueDebit.debit ticks
      let (r,tail,i) ← QueueInput.parse k xs
      let (y,t) ← ResidualAnswer.visit r
      match y with
      | .found z => return (some z,d+i+t)
      | .next ts =>
        let (zs,w) := QueueOutput.store ts tail
        let (a,u) ← ResidualQueue.loop k ys zs
        return (a,d+i+t+w+u)) := by
  rw [ResidualQueue.loop,if_neg h]
  split <;> rename_i he <;> rw [he] <;> rfl

/-- The original semantic recursion supplies a reference for all bit inputs,
including ill-formed records and exhausted counters. -/
theorem simulation (k : ℕ) (ticks xs : Bits) :
    match ResidualQueue.loop k ticks xs with
    | none => loop k ticks xs = none
    | some (a,u) => ∃ v, loop k ticks xs = some (a,v) ∧
        u ≤ v ∧ v ≤ u+4*CounterBits.value ticks+3 := by
  induction hj : CounterBits.value ticks using Nat.strong_induction_on generalizing ticks xs with
  | h m ih =>
    by_cases hn : xs = []
    · subst xs
      rw [nil,ResidualQueue.loop,if_pos rfl]
      exact ⟨3,rfl,by omega,by omega⟩
    rw [visit k ticks xs hn,prior k ticks xs hn]
    cases hd : QueueDebit.debit ticks with
    | none => rfl
    | some b =>
      obtain ⟨ys,d⟩ := b
      have hlt := QueueDebit.decreases hd
      rw [hj] at hlt
      cases hi : QueueInput.parse k xs with
      | none => simp
      | some q =>
        obtain ⟨r,tail,i⟩ := q
        cases hv : ResidualAnswer.visit r with
        | none => simp [hv]
        | some a =>
          obtain ⟨a,t⟩ := a
          cases a with
          | found z =>
            simp only [hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
            exact ⟨_,rfl,by omega,by omega⟩
          | next ts =>
            obtain ⟨zs,w,hw⟩ : ∃ zs w, QueueOutput.store ts tail = (zs,w) :=
              ⟨_,_,rfl⟩
            have hs := ih _ hlt ys zs rfl
            cases he : ResidualQueue.loop k ys zs with
            | none =>
              rw [he] at hs
              change loop k ys zs = none at hs
              simp [hv,hw,he,hs]
            | some a =>
              obtain ⟨a,u⟩ := a
              rw [he] at hs
              obtain ⟨v,hh,hl,hu⟩ := hs
              simp only [hv,hw,he,hh,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
              exact ⟨_,rfl,by omega,by omega⟩

theorem cost {k : ℕ} {ticks xs : Bits} {a : TapeEnd.Answer k} {u : ℕ}
    (h : ResidualQueue.loop k ticks xs = some (a, u)) :
    ∃ v, loop k ticks xs = some (a,v) ∧ u ≤ v ∧ v ≤ u+4*CounterBits.value ticks+3 := by
  have he := simulation k ticks xs
  rw [h] at he
  exact he

end FlatnessBits.QueueGuard
