/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Package each record with a shared unary counter. A temporary separator
protects the unread input as the counter moves between the two stacks. -/
namespace FlatnessBits.RecordCopies
open Binary Polynomial

def code : Program :=
  [.pop false 14 5 1, .pop false 14 2 2, .pop false 14 5 3,
   .pop false 14 4 4, .push true true 2,
   .pop false 14 15 6, .emit true 7, .emit true 8, .emit true 9,
   .emit true 10, .emit true 11, .emit true 12, .emit true 13,
   .pop false 14 28 29, .halt,
   .emit true 16, .emit true 17, .emit true 18, .emit false 19,
   .emit true 20, .emit false 21, .push false false 22,
   .pop true 26 23 23, .emit true 24, .emit true 25, .push false true 22,
   .pop false 14 27 30, .emit false 5, .emit false 5, .emit true 5,
   .push true true 26]

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let p ← r
  return (p.1, p.2 + 1)

private def ticks : ℕ → Option (Bits × ℕ) → Option (Bits × ℕ)
  | 0, r => r
  | n + 1, r => tick (ticks n r)

private theorem ticks_some (n f : ℕ) (out : Bits) :
    ticks n (some (out, f)) = some (out, f + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ticks, ih]; rfl

private abbrev ones (k : ℕ) := List.replicate k true

private def resumeAt (k : ℕ) (tail out : Bits) (f : ℕ) : Prop :=
  ∀ acc, execute code f ⟨5, tail, ones k, acc⟩ = some (acc.reverse ++ out, f)

private theorem restore (n k : ℕ) (tail out acc : Bits) (f : ℕ)
    (h : resumeAt (n + k) tail out f) :
    execute code (f + 2 * n + 2) ⟨26, ones n ++ false :: tail, ones k, acc⟩ =
      some (acc.reverse ++ false :: out, f + 2 * n + 2) := by
  induction n generalizing k with
  | zero =>
    rw [zero_add] at h
    have he : execute code (f + 2) ⟨26, false :: tail, ones k, acc⟩ =
        ticks 2 (execute code f ⟨5, tail, ones k, false :: acc⟩) := rfl
    change execute code (f + 2) ⟨26, false :: tail, ones k, acc⟩ = _
    rw [he, h, ticks_some, List.reverse_cons, List.append_assoc, List.singleton_append]
  | succ n ih =>
    have hr := ih (k + 1) (by rwa [show n + (k + 1) = n + 1 + k by omega])
    let t := f + 2 * n + 2
    have he : execute code (t + 2) ⟨26, ones (n + 1) ++ false :: tail, ones k, acc⟩ =
        ticks 2 (execute code t ⟨26, ones n ++ false :: tail, ones (k + 1), acc⟩) := rfl
    rw [show f + 2 * (n + 1) + 2 = t + 2 by unfold t; omega, he]
    unfold t
    rw [hr, ticks_some]

private theorem counter (k n : ℕ) (tail out acc : Bits) (f : ℕ)
    (h : resumeAt (n + k) tail out f) :
    execute code (f + 2 * n + 6 * k + 3) ⟨22, ones n ++ false :: tail, ones k, acc⟩ =
      some (acc.reverse ++ frame (ones k) ++ out, f + 2 * n + 6 * k + 3) := by
  induction k generalizing n acc with
  | zero =>
    have he : execute code (f + 2 * n + 3) ⟨22, ones n ++ false :: tail, [], acc⟩ =
        tick (execute code (f + 2 * n + 2) ⟨26, ones n ++ false :: tail, [], acc⟩) := rfl
    change execute code (f + 2 * n + 3) ⟨22, ones n ++ false :: tail, ones 0, acc⟩ = _
    change execute code (f + 2 * n + 3) ⟨22, ones n ++ false :: tail, ones 0, acc⟩ =
        some (acc.reverse ++ [false] ++ out, f + 2 * n + 3)
    change execute code (f + 2 * n + 3) ⟨22, ones n ++ false :: tail, [], acc⟩ = _
    rw [he, List.append_assoc, List.singleton_append]
    have hr := restore n 0 tail out acc f h
    change execute code _ ⟨26, _, [], _⟩ = _ at hr
    rw [hr]
    rfl
  | succ k ih =>
    let t := f + 2 * (n + 1) + 6 * k + 3
    have he : execute code (t + 4) ⟨22, ones n ++ false :: tail, ones (k + 1), acc⟩ =
        ticks 4 (execute code t ⟨22, ones (n + 1) ++ false :: tail, ones k,
          true :: true :: acc⟩) := rfl
    have hr := ih (n + 1) (true :: true :: acc)
      (by rwa [show n + 1 + k = n + (k + 1) by omega])
    rw [show f + 2 * n + 6 * (k + 1) + 3 = t + 4 by unfold t; omega, he]
    unfold t
    rw [hr, ticks_some, List.reverse_cons, List.reverse_cons, List.append_assoc,
      List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append,
      List.append_assoc]
    rfl

private def record (k : ℕ) (x : Bits) := frame (frame (frame x) ++ ones k)

private theorem one (k : ℕ) (x tail out acc : Bits) (f : ℕ) (h : resumeAt k tail out f) :
    execute code (f + 10 * x.length + 6 * k + 11) ⟨5, frame x ++ tail, ones k, acc⟩ =
      some (acc.reverse ++ record k x ++ out, f + 10 * x.length + 6 * k + 11) := by
  induction x generalizing acc with
  | nil =>
    let t := f + 2 * 0 + 6 * k + 3
    let a := false :: true :: false :: true :: true :: true :: acc
    have he : execute code (t + 8) ⟨5, frame [] ++ tail, ones k, acc⟩ =
        ticks 8 (execute code t ⟨22, ones 0 ++ false :: tail, ones k, a⟩) := rfl
    have hr := counter k 0 tail out a f (by rwa [zero_add])
    rw [show f + 10 * ([] : Bits).length + 6 * k + 11 = t + 8 by
      unfold t; rw [List.length_nil], he]
    unfold t
    rw [hr, ticks_some]
    simp [a, record, frame]
  | cons b x ih =>
    let t := f + 10 * x.length + 6 * k + 11
    let a := b :: true :: true :: true :: true :: true :: true :: true :: acc
    have he : execute code (t + 10) ⟨5, frame (b :: x) ++ tail, ones k, acc⟩ =
        ticks 10 (execute code t ⟨5, frame x ++ tail, ones k, a⟩) := by cases b <;> rfl
    rw [List.length_cons, show f + 10 * (x.length + 1) + 6 * k + 11 = t + 10 by
      unfold t; omega, he]
    unfold t
    rw [ih, ticks_some]
    simp [a, record, frame]

def time (k : ℕ) : List Bits → ℕ
  | [] => 2
  | x :: xs => time k xs + 10 * x.length + 6 * k + 11

private theorem all_records (k : ℕ) (xs : List Bits) :
    resumeAt k (xs.flatMap frame) (xs.flatMap (record k)) (time k xs) := by
  induction xs with
  | nil =>
    intro acc
    simp only [time, List.flatMap_nil, List.append_nil]
    rfl
  | cons x xs ih =>
    intro acc
    rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc]
    exact one k x _ _ acc _ ih

private theorem header (m n : ℕ) (tail out : Bits) (f : ℕ) (h : resumeAt (m + n) tail out f) :
    execute code (f + 3 * m + 1) ⟨2, frame (ones m) ++ tail, ones n, []⟩ =
      some (out, f + 3 * m + 1) := by
  induction m generalizing n with
  | zero =>
    rw [zero_add] at h
    change tick (execute code f ⟨5, tail, ones n, []⟩) = _
    rw [h]
    rfl
  | succ m ih =>
    have hr := ih (n + 1) (by rwa [show m + (n + 1) = m + 1 + n by omega])
    let t := f + 3 * m + 1
    have he : execute code (t + 3) ⟨2, frame (ones (m + 1)) ++ tail, ones n, []⟩ =
        ticks 3 (execute code t ⟨2, frame (ones m) ++ tail, ones (n + 1), []⟩) := rfl
    rw [show f + 3 * (m + 1) + 1 = t + 3 by unfold t; omega, he]
    unfold t
    rw [hr, ticks_some]

def cost (k : ℕ) (xs : List Bits) := time k xs + 3 * k + 3

theorem execution (k : ℕ) (xs : List Bits) :
    run code (frame (ones (k + 1)) ++ xs.flatMap frame) (cost k xs) =
      some (xs.flatMap (fun x ↦ frame (frame (frame x) ++ List.replicate k true)), cost k xs) := by
  have hr := header k 0 _ _ _ (all_records k xs)
  change ticks 2 (execute code (time k xs + 3 * k + 1)
    ⟨2, frame (ones k) ++ xs.flatMap frame, ones 0, []⟩) = _
  rw [hr, ticks_some]
  rfl

def fuel (n : ℕ) := (6 * n + 11) * n + 3 * n + 5

def routine : BitRoutine :=
  ⟨code, fuel, ⟨(6 * X + 11) * X + 3 * X + 5, fun n ↦ by
    simp only [eval_add, eval_mul, eval_ofNat, eval_X, fuel]⟩⟩

private theorem time_bound (k : ℕ) (xs : List Bits) :
    time k xs ≤ (6 * k + 11) * (xs.flatMap frame).length + 2 := by
  induction xs with
  | nil => simp [time]
  | cons x xs ih =>
    rw [time, List.flatMap_cons, List.length_append, SignedSum.frame_size]
    nlinarith

theorem emits (k : ℕ) (xs : List Bits) :
    routine.Emits (frame (List.replicate (k + 1) true) ++ xs.flatMap frame)
      (xs.flatMap (fun x ↦ frame (frame (frame x) ++ List.replicate k true))) := by
  let n := (frame (List.replicate (k + 1) true) ++ xs.flatMap frame).length
  have hk : k ≤ n := by
    unfold n
    rw [List.length_append, SignedSum.frame_size, List.length_replicate]
    omega
  have hx : (xs.flatMap frame).length ≤ n := by unfold n; rw [List.length_append]; omega
  have hb : cost k xs ≤ fuel n := by
    have := Nat.mul_le_mul (show 6 * k + 11 ≤ 6 * n + 11 by omega) hx
    have := time_bound k xs
    unfold cost fuel
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨cost k xs, ?_⟩
  change run code _ (fuel n) = _
  rw [hd]
  exact stable (execution k xs) d

theorem empty : routine.Emits (frame []) [] := by
  refine ⟨3, ?_⟩
  rfl

end FlatnessBits.RecordCopies
