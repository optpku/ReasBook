/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueGuard

/-! Start with the queue alone on the standard input stack. The finite
prefix, specialized to the initial clock, sets up the right stack.
The suffix left by the parser is observed through ReadDigits.trace. -/
namespace FlatnessBits.QueueBoot
open ReadDigits (trace)
open ProgramChain (move shift shift_step)
open QueueFront (add raw fuel)
open LiftPath BranchTape

theorem relocated (pre q : Program) (s : Config) (f : ℕ) :
    trace (pre ++ q.map (shift pre.length)) f (move pre.length s) =
      trace q f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    have get : (pre ++ q.map (shift pre.length))[(move pre.length s).pc]? =
        q[s.pc]?.map (shift pre.length) := by
      simp only [move, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_map]
    rw [trace, trace, get]
    cases hx : q[s.pc]? with
    | none => rfl
    | some i =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, shift_step]
      cases h : advance s i with
      | none => rfl
      | some s' => simp only [Option.map_some, ih]

def load : Bits → Program
  | [] => QueueFront.code
  | b :: bs => .push true b 1 :: (load bs).map (shift 1)

def code (ticks : Bits) := load ticks.reverse

private theorem loading (bs xs ys : Bits) (f : ℕ) :
    trace (load bs) (f + bs.length) ⟨0, xs, ys, []⟩ =
      add bs.length (trace QueueFront.code f ⟨0, xs, bs.reverse ++ ys, []⟩) := by
  induction bs generalizing ys with
  | nil =>
    simp only [load, List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append]
    generalize trace _ _ _ = v
    rcases v with _ | ⟨a,x,t⟩ <;> rfl
  | cons b bs ih =>
    have he := relocated [.push true b 1] (load bs) ⟨0,xs,b :: ys,[]⟩ (f + bs.length)
    change trace (load (b :: bs)) (f + bs.length) ⟨1,xs,b :: ys,[]⟩ = _ at he
    change add 1 (trace (load (b :: bs)) (f + bs.length) ⟨1,xs,b :: ys,[]⟩) = _
    rw [he, ih, QueueFront.plus, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons]

theorem start (ticks xs : Bits) :
    trace (code ticks) (fuel ticks xs + ticks.length) ⟨0,xs,[],[]⟩ =
      add ticks.length (raw ticks xs) := by
  simpa only [code, raw, List.reverse_reverse, List.append_nil, List.length_reverse] using
    loading ticks.reverse xs [] (fuel ticks xs)

theorem standard (ticks xs : Bits) :
    run (code ticks) xs (fuel ticks xs + ticks.length) =
      (raw ticks xs).map (fun v ↦ (v.1, v.2.2 + ticks.length)) := by
  unfold run
  rw [← ReadDigits.projection, start]
  rcases raw ticks xs with _ | ⟨a,x,t⟩ <;> rfl

def pay {α : Type} (k : ℕ) (v : Option (α × ℕ)) :=
  v.map fun a ↦ (a.1, k + a.2)

private theorem decode (ticks : Bits) (v : QueueFront.Result) :
    QueueFront.decode ticks (add ticks.length v) =
      pay ticks.length (QueueFront.decode ticks v) := by
  rcases v with _ | ⟨out, x, t⟩
  · rfl
  cases out with
  | nil => rfl
  | cons b ys =>
    cases b
    · simp only [QueueFront.decode, add, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Bool.false_eq_true, if_false]
      cases ys.drop ticks.length with
      | nil => rfl
      | cons b ds => cases b <;> simp [pay, Nat.add_comm]
    · simp [QueueFront.decode, add, pay, Nat.add_comm]

private theorem consume (k d : ℕ) (v : Option (Option (Bits × ℕ × Bits) × ℕ)) :
    QueueEntry.consume k (pay d v) = pay d (QueueEntry.consume k v) := by
  rcases v with _ | ⟨_ | ⟨ys, m, s⟩, t⟩
  · rfl
  · rfl
  cases hr : QueueEntry.rest k m s with
  | none => simp [QueueEntry.consume, pay, hr]
  | some a =>
    obtain ⟨r, tail, i⟩ := a
    simp [QueueEntry.consume, pay, hr, Nat.add_assoc]

def read (n : ℕ) (ticks xs : Bits) :=
  QueueEntry.consume n (QueueFront.decode ticks
    (trace (code ticks) (fuel ticks xs + ticks.length) ⟨0, xs, [], []⟩))

theorem read_eq (n : ℕ) (ticks xs : Bits) :
    read n ticks xs = pay ticks.length (QueueEntry.read n ticks xs) := by
  rw [read, start, decode, consume]
  rfl

def process (n : ℕ) (ticks xs : Bits) : Option (TapeEnd.Answer n × ℕ) :=
  match read n ticks xs with
  | none => none
  | some (none, g) => some (none, g)
  | some (some (ys, r, tail), g) => do
    let (y, t) ← ResidualAnswer.visit r
    match y with
    | .found z => return (some z, g + t)
    | .next ts =>
      let (zs, w) := QueueOutput.store ts tail
      let (a, u) ← QueueGuard.loop n ys zs
      return (a, g + t + w + u)

theorem exact (n : ℕ) (ticks xs : Bits) :
    process n ticks xs = pay ticks.length (QueueGuard.loop n ticks xs) := by
  rw [process, read_eq, QueueGuard.loop]
  cases h : QueueEntry.read n ticks xs with
  | none => rfl
  | some a =>
    obtain ⟨_ | ⟨ys, r, tail⟩, g⟩ := a
    · rfl
    cases hv : ResidualAnswer.visit r with
    | none => simp [pay, hv]
    | some a =>
      obtain ⟨_ | ts, t⟩ := a
      · simp [pay, hv, Nat.add_assoc]
      obtain ⟨zs, w, hw⟩ : ∃ zs w, QueueOutput.store ts tail = (zs, w) := ⟨_, _, rfl⟩
      cases hu : QueueGuard.loop n ys zs with
      | none => simp [pay, hv, hw, hu]
      | some a =>
        obtain ⟨b, u⟩ := a
        simp [pay, hv, hw, hu, Nat.add_assoc]

end FlatnessBits.QueueBoot
