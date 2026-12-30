/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueLedger
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueWire

/-! Replacing the entry reader throughout the residual queue.  The structural
counter only bounds host recursion. The entries charged by the executable loop
come from the framed program, the reader traces, visit and store. -/
namespace FlatnessBits.FramedQueue
open BranchTape LiftPath ResidualStorage QueueLedger
variable {k : ℕ}

def loop (k : ℕ) : ℕ → Bits → Bits → Option (TapeEnd.Answer k × ℕ)
  | 0, _, _ :: _ => none
  | 0, ticks, [] => do
    let (none, g) ← QueueWire.resume k ticks [] | none
    return (none, g)
  | j + 1, ticks, xs => do
    let (head, g) ← QueueWire.resume k ticks xs
    match head with
    | none => return (none, g)
    | some (ys, r, tail) =>
      let (y, t) ← ResidualAnswer.visit r
      match y with
      | .found z => return (some z, g + t)
      | .next ts =>
        let (zs, w) := QueueOutput.store ts tail
        let (a, u) ← loop k j ys zs
        return (a, g + t + w + u)

def process (k : ℕ) (ticks xs : Bits) := loop k (CounterBits.value ticks) ticks xs

theorem empty {k g : ℕ} {ticks : Bits} (h : QueueWire.resume k ticks [] = some (none, g)) :
    process k ticks [] = some (none, g) := by
  unfold process
  cases CounterBits.value ticks <;> rw [loop, h] <;> rfl

theorem decrement {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d)) :
    CounterBits.value ticks = CounterBits.value ys + 1 := by
  rw [QueueDebit.result, Option.map_eq_some_iff] at hd
  obtain ⟨z, hz, h⟩ := hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact (CounterBits.spec hz).1

/-- Composition of successful subprograms need not preserve a failing PC.
Reject a live queue when its structural fuel is exhausted, before dispatch. -/
theorem exhausted {ticks xs : Bits} (hz : CounterBits.value ticks = 0) (hn : xs ≠ []) :
    process k ticks xs = none := by
  rw [process, hz]
  cases xs with
  | nil => contradiction
  | cons => rfl

structure Reading where
  bits : ℕ
  steps : ℕ

/-- Each live record is paired with the length of the *whole* queue fed
to the reader. Exhaustion has a separate read, unlike an early hit. -/
inductive Trace {k : ℕ} :
    Bits → Queue k → TapeEnd.Answer k → ℕ → List Visit → List Reading → Prop
  | empty {ticks : Bits} {g : ℕ} (read : QueueWire.resume k ticks [] = some (none, g)) :
      Trace ticks ([] : Queue k) none 3 [] [⟨0, g⟩]
  | found {ticks ys : Bits} {r : Residual k} {rs : Queue k} {z : Fin k → ℤ} {d i t g : ℕ}
      (clock : QueueDebit.debit ticks = some (ys, d))
      (prior : QueueInput.parse k (encode (r :: rs)) = some (r, encode rs, i))
      (read : QueueWire.resume k ticks (encode (r :: rs)) = some (some (ys, r, encode rs), g))
      (solve : ResidualAnswer.visit r = some (.found z, t)) :
      Trace ticks (r :: rs) (some z) (4 + d + i + t) [⟨d, i, t, 0⟩]
        [⟨(encode (r :: rs)).length, g⟩]
  | step {ticks ys : Bits} {r : Residual k} {rs ts : Queue k}
      {a : TapeEnd.Answer k} {d i t g u : ℕ} {vs : List Visit} {ls : List Reading}
      (clock : QueueDebit.debit ticks = some (ys, d))
      (prior : QueueInput.parse k (encode (r :: rs)) = some (r, encode rs, i))
      (read : QueueWire.resume k ticks (encode (r :: rs)) = some (some (ys, r, encode rs), g))
      (solve : ResidualAnswer.visit r = some (.next ts, t))
      (rest : Trace ys (ts ++ rs) a u vs ls) :
      Trace ticks (r :: rs) a (4 + d + i + t + QueueOutput.debit ts rs + u)
        (⟨d, i, t, QueueOutput.debit ts rs⟩ :: vs) (⟨(encode (r :: rs)).length, g⟩ :: ls)

variable {ticks rem : Bits} {rs : Queue k} {a : TapeEnd.Answer k}
  {u : ℕ} {vs : List Visit} {ls : List Reading}

theorem replay (h : History ticks rs a u vs rem) : ∃ ls, Trace ticks rs a u vs ls := by
  induction h with
  | empty ticks =>
    obtain ⟨p, hp⟩ := QueueWire.uniform k ticks.length
    obtain ⟨g, hg, _⟩ := QueueWire.finish (ticks := ticks) hp rfl
    exact ⟨_, .empty hg⟩
  | @found ticks ys r rs z d i t hd hi hv =>
    obtain ⟨p, hp⟩ := QueueWire.uniform k ticks.length
    obtain ⟨g, hg, _⟩ := QueueWire.pending hp rfl hd r (encode rs)
    exact ⟨_, .found hd hi hg hv⟩
  | @step ticks ys rem r rs ts a d i t u vs hd hi hv _ ih =>
    obtain ⟨p, hp⟩ := QueueWire.uniform k ticks.length
    obtain ⟨g, hg, _⟩ := QueueWire.pending hp rfl hd r (encode rs)
    obtain ⟨ls, hl⟩ := ih
    exact ⟨_, .step hd hi hg hv hl⟩

def retained (v : Visit) := v.solve + v.write
def cost (vs : List Visit) (ls : List Reading) :=
  (vs.map retained).sum + (ls.map Reading.steps).sum

theorem executed (h : Trace ticks rs a u vs ls) :
    process k ticks (encode rs) = some (a, cost vs ls) := by
  induction h with
  | empty hg => simpa [cost] using empty hg
  | found hd _ hg hv =>
    rw [process, decrement hd, loop, hg]
    simp only [Option.bind_eq_bind, Option.bind_some, hv, Option.pure_def, cost,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, retained]
    simp [Nat.add_comm]
  | step hd _ hg hv _ ih =>
    rw [process, decrement hd, loop, hg]
    unfold process at ih
    simp only [Option.bind_eq_bind, Option.bind_some, hv, QueueOutput.stored, ih,
      Option.pure_def, cost, List.map_cons, List.sum_cons, retained]
    congr 2
    omega

theorem visits (h : Trace ticks rs a u vs ls) :
    ls.length = vs.length + (if a.isSome then 0 else 1) ∧ (vs.map retained).sum ≤ u := by
  induction h with
  | empty => exact ⟨rfl, Nat.zero_le _⟩
  | found => simp [retained]
  | step _ _ _ _ _ ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, retained]
    omega

theorem written (ts rs : Queue k) : (encode (ts ++ rs)).length ≤ QueueOutput.debit ts rs := by
  rw [show encode (ts ++ rs) = encode ts ++ encode rs by simp [encode],
    List.length_append, QueueOutput.debit]
  omega

end FlatnessBits.FramedQueue
