/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueHeader

/-! Preserve the clock and both size fields. A second copy of just the
two size fields is consumed by the row and column counters. -/
namespace FlatnessBits.QueuePair
open Binary ProgramChain Polynomial

def block (i : ℕ) : Program :=
  [.pop false 27 (i + 1) (i + 3), .emit false (i + 2), .push true false (i + 10),
   .emit true (i + 4), .push true true (i + 5), .pop false 27 (i + 6) (i + 7),
   .emit false (i + 8), .emit true (i + 9), .push true false i, .push true true i]

def body : Program := block 0 ++ block 10 ++
  [.pop true 23 21 22, .push false false 20, .push false true 20,
   .pop false 26 24 25, .emit false 23, .emit true 23, .halt]

private theorem field (i : ℕ) (hi : i = 0 ∨ i = 10) (x tail r a : Bits) :
    Steps body ⟨i, frame x ++ tail, r, a⟩
      ⟨i + 10, tail, (frame x).reverse ++ r, (frame x).reverse ++ a⟩
      (3 * (frame x).length) := by
  induction x generalizing r a with
  | nil =>
    rcases hi with rfl | rfl <;>
      exact step rfl rfl (step rfl rfl (step rfl rfl stop))
  | cons b x ih =>
    have h : Steps body ⟨i, frame (b :: x) ++ tail, r, a⟩
        ⟨i, frame x ++ tail, b :: true :: r, b :: true :: a⟩ 6 := by
      rcases hi with rfl | rfl <;> cases b <;>
        exact step rfl rfl (step rfl rfl (step rfl rfl
          (step rfl rfl (step rfl rfl (step rfl rfl stop)))))
    have he := join h (ih _ _)
    simp only [frame, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    rw [show 3 * ((frame x).length + 1 + 1) = 6 + 3 * (frame x).length by omega]
    exact he

private theorem echo (x a : Bits) :
    execute body (2 * x.length + 2) ⟨23, x, [], a⟩ =
      some (a.reverse ++ x, 2 * x.length + 2) := by
  induction x generalizing a with
  | nil => rw [List.append_nil]; rfl
  | cons b x ih =>
    have h : Steps body ⟨23, b :: x, [], a⟩ ⟨23, x, [], b :: a⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    have he := h (ih _)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at he
    rw [List.length_cons, Nat.mul_succ]
    exact he

private theorem restore (r tail a : Bits) :
    Steps body ⟨20, tail, r, a⟩ ⟨23, r.reverse ++ tail, [], a⟩ (2 * r.length + 1) := by
  induction r generalizing tail with
  | nil => exact step rfl rfl stop
  | cons b r ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2 * (r.length + 1) + 1 = 2 * r.length + 1 + 2 by omega]
    cases b <;> exact step rfl rfl (step rfl rfl (ih _))

theorem run_body (x y tail : Bits) :
    let z := frame x ++ frame y
    let t := 7 * z.length + 2 * tail.length + 3
    run body (z ++ tail) t = some (z ++ (z ++ tail), t) := by
  intro z t
  have h := join (field 0 (.inl rfl) x (frame y ++ tail) [] [])
    (field 10 (.inr rfl) y tail _ _)
  simp only [List.append_nil] at h
  rw [← List.reverse_append, ← List.append_assoc] at h
  have hr := join h (restore _ _ _)
  rw [List.reverse_reverse, List.length_reverse] at hr
  have he := hr (echo _ _)
  rw [List.reverse_reverse, List.length_append, List.length_append] at he
  unfold t z
  rw [List.length_append, show 7 * ((frame x).length + (frame y).length) +
    2 * tail.length + 3 = 2 * ((frame x).length + (frame y).length + tail.length) + 2 +
    (3 * (frame x).length + 3 * (frame y).length + (2 * ((frame x).length +
    (frame y).length) + 1)) by omega]
  exact he

def pass (p : Program) : Program :=
  [.pop false 3 1 2, .emit false 3, .emit true 3] ++ p.map (shift 3)

def keep : ℕ → Program
  | 0 => body
  | j + 1 => pass (keep j)

private theorem preserve (x : Bits) {y z : Bits} {t : ℕ} (h : run body y t = some (z, t)) :
    run (keep x.length) (x ++ y) (t + 2 * x.length) = some (x ++ z, t + 2 * x.length) := by
  induction x with
  | nil => exact h
  | cons b x ih =>
    let p := keep x.length
    have hh : Steps (pass p) ⟨0, (b :: x) ++ y, [], []⟩ ⟨3, x ++ y, [], [b]⟩ 2 := by
      cases b
      · exact step (i := .pop false 3 1 2) rfl rfl (step (i := .emit false 3) rfl rfl stop)
      · exact step (i := .pop false 3 1 2) rfl rfl (step (i := .emit true 3) rfl rfl stop)
    have he := SignBranch.write_prefix [b] ih
    rw [← relocated [.pop false 3 1 2, .emit false 3, .emit true 3]] at he
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    exact hh he

def routine (w : ℕ) : BitRoutine :=
  ⟨keep (2 * (w + 2)), fun l ↦ 7 * l + 3, ⟨7 * X + 3, fun _ ↦ by simp⟩⟩

def header (ys : Bits) (m n : ℕ) :=
  frame (QueueHeader.output ys m) ++ natural n

theorem emits (ys : Bits) (m n : ℕ) (tail : Bits) :
    (routine ys.length).Emits (header ys m n ++ tail)
      (header ys m n ++ (natural m ++ natural n ++ tail)) := by
  let x := false :: (ys ++ [true])
  let pre := x.flatMap fun b ↦ [true, b]
  have hp : pre.length = 2 * (ys.length + 2) := by
    have he : pre.length + 1 = 2 * x.length + 1 := by
      have hh := SystemFrames.frame_length x
      rw [FramePair.frame_eq, List.length_append, List.length_singleton] at hh
      exact hh
    simp only [x, List.length_cons, List.length_append, List.length_nil] at he
    omega
  have h : header ys m n = pre ++ (frame m.bits ++ frame n.bits) := by
    have hh : QueueHeader.output ys m = x ++ m.bits := rfl
    simp only [header, hh, FramePair.natural_frame, FramePair.frame_eq, List.flatMap_append,
      List.append_assoc, pre]
  obtain ⟨t, ht⟩ : ∃ t, run body ((frame m.bits ++ frame n.bits) ++ tail) t =
      some ((frame m.bits ++ frame n.bits) ++ ((frame m.bits ++ frame n.bits) ++ tail), t) ∧
      t = 7 * (frame m.bits ++ frame n.bits).length + 2 * tail.length + 3 :=
    ⟨_, run_body _ _ _, rfl⟩
  obtain ⟨ht, rfl⟩ := ht
  have he := preserve pre ht
  rw [h, FramePair.natural_frame, FramePair.natural_frame, List.append_assoc pre,
    List.append_assoc pre]
  rw [hp] at he
  refine ⟨_, run_mono he ?_⟩
  simp only [routine, List.length_append]
  omega

end FlatnessBits.QueuePair
