/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Repeat a block according to a unary counter. The left stack holds
the remaining counter below the framed reversed copy built on each pass.
The same loader handles both the initial frame and all subsequent ones. -/

namespace FlatnessBits.RepeatBlock
open Binary Polynomial

def code : Program :=
  [.pop false 14 4 1, .pop false 14 2 3, .push true false 0, .push true true 0,
   .pop false 11 14 5, .push false false 6,
   .pop true 0 7 8, .emit false 9, .emit true 10,
   .push false false 15, .push false true 15,
   .pop true 14 12 13, .emit false 11, .emit true 11, .halt, .push false true 6]

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let p ← r
  return (p.1, p.2 + 1)

private theorem load (x tail acc stack out : Bits) (f : ℕ)
    (h : execute code f ⟨4, tail, x.reverse ++ stack, acc⟩ = some (out, f)) :
    execute code (f + 1 + 3 * x.length) ⟨0, frame x ++ tail, stack, acc⟩ =
      some (out, f + 1 + 3 * x.length) := by
  induction x generalizing stack with
  | nil =>
    change tick (execute code f ⟨4, tail, stack, acc⟩) = _
    rw [show execute code f ⟨4, tail, stack, acc⟩ = some (out, f) from h]
    rfl
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    let t := f + 1 + 3 * x.length
    have he : execute code (t + 3) ⟨0, frame (b :: x) ++ tail, stack, acc⟩ =
        tick (tick (tick (execute code t ⟨0, frame x ++ tail, b :: stack, acc⟩))) := by
      cases b <;> rfl
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, he]
    unfold t
    rw [ih _ h]
    rfl

private theorem copy (x tail acc stack out : Bits) (f : ℕ)
    (h : execute code f ⟨0, frame (x.reverse ++ stack) ++ tail, [], x.reverse ++ acc⟩ =
      some (out, f)) :
    execute code (f + 1 + 4 * x.length) ⟨6, frame stack ++ tail, x, acc⟩ =
      some (out, f + 1 + 4 * x.length) := by
  induction x generalizing stack acc with
  | nil =>
    change tick (execute code f ⟨0, frame stack ++ tail, [], acc⟩) = _
    rw [show execute code f ⟨0, frame stack ++ tail, [], acc⟩ = some (out, f) from h]
    rfl
  | cons b x ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    let t := f + 1 + 4 * x.length
    have he : execute code (t + 4) ⟨6, frame stack ++ tail, b :: x, acc⟩ =
        tick (tick (tick (tick (execute code t
          ⟨6, frame (b :: stack) ++ tail, x, b :: acc⟩)))) := by cases b <;> rfl
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, he]
    unfold t
    rw [ih _ _ h]
    rfl

private theorem last (x acc : Bits) :
    execute code (2 * x.length + 2) ⟨11, [], x, acc⟩ =
      some (acc.reverse ++ x, 2 * x.length + 2) := by
  induction x generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b x ih =>
    let f := 2 * x.length + 2
    have he : execute code (f + 2) ⟨11, [], b :: x, acc⟩ =
        tick (tick (execute code f ⟨11, [], x, b :: acc⟩)) := by cases b <;> rfl
    rw [List.length_cons, show 2 * (x.length + 1) + 2 = f + 2 by unfold f; omega, he]
    unfold f
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

private def passes (m n : ℕ) := m * (7 * n + 4) + 2 * n + 3

private theorem loop (m : ℕ) (x acc : Bits) :
    execute code (passes m x.length) ⟨4, List.replicate m true, x, acc⟩ =
      some (acc.reverse ++ (List.replicate m x).flatten ++ x, passes m x.length) := by
  induction m generalizing acc with
  | zero =>
    simp only [passes, zero_mul, zero_add, List.replicate_zero, List.flatten_nil, List.append_nil]
    change tick (execute code (2 * x.length + 2) ⟨11, [], x, acc⟩) = _
    rw [last]
    rfl
  | succ m ih =>
    have hl := load x.reverse (List.replicate m true) (x.reverse ++ acc) []
      _ _ (by simpa only [List.reverse_reverse, List.append_nil] using ih (x.reverse ++ acc))
    rw [List.length_reverse] at hl
    have hc := copy x (List.replicate m true) acc [] _ _
      (by simpa only [List.append_nil] using hl)
    have he : passes (m + 1) x.length =
        passes m x.length + 1 + 3 * x.length + 1 + 4 * x.length + 2 := by
      unfold passes
      rw [Nat.succ_mul]
      omega
    rw [he, List.replicate_succ, List.replicate_succ, List.flatten_cons]
    change tick (tick (execute code _ ⟨6, frame [] ++ List.replicate m true, x, acc⟩)) = _
    rw [hc]
    simp [tick]

def cost (m n : ℕ) := m * (7 * n + 4) + 5 * n + 4

theorem execution (m : ℕ) (x : Bits) :
    run code (frame x.reverse ++ List.replicate m true) (cost m x.length) =
      some ((List.replicate m x).flatten ++ x, cost m x.length) := by
  have h := load x.reverse (List.replicate m true) [] [] _ _
    (by simpa only [List.reverse_reverse, List.append_nil, List.reverse_nil, List.nil_append]
      using loop m x [])
  rw [List.length_reverse, show passes m x.length + 1 + 3 * x.length = cost m x.length by
    unfold passes cost; omega] at h
  exact h

def fuel (n : ℕ) := n * (7 * n + 4) + 5 * n + 4

def routine : BitRoutine :=
  ⟨code, fuel, ⟨X * (7 * X + 4) + 5 * X + 4, fun n ↦ by
    simp only [eval_add, eval_mul, eval_ofNat, eval_X, fuel]⟩⟩

theorem bound (m : ℕ) (x : Bits) :
    cost m x.length ≤ fuel (frame x.reverse ++ List.replicate m true).length := by
  rw [List.length_append, SignedSum.frame_size, List.length_reverse, List.length_replicate]
  have hx : x.length ≤ 2 * x.length + 1 + m := by omega
  have hm : m ≤ 2 * x.length + 1 + m := by omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hm
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _)) (Nat.mul_le_mul_left _ hx)) _

theorem emits (m : ℕ) (x : Bits) :
    routine.Emits (frame x.reverse ++ List.replicate m true) ((List.replicate m x).flatten ++ x) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (bound m x)
  refine ⟨cost m x.length, ?_⟩
  simp only [routine, hk]
  exact stable (execution m x) k

end FlatnessBits.RepeatBlock
