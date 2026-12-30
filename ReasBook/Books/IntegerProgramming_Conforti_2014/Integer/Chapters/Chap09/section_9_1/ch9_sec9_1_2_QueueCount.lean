/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueuePair
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryRows

/-! Produce one marker per right-hand side, then one per coefficient.
The two counters are in reverse consumption order. -/
namespace FlatnessBits.QueueCount
open ProgramChain Polynomial
def marks (m : ℕ) := List.replicate m true
def tape (m n : ℕ) (tail : Bits) := marks m ++ false :: (marks n ++ false :: tail)

def code : Program :=
  [.pop false 15 3 1, .emit true 2, .push true true 0, .emit false 4,
   .pop false 15 11 5, .push false false 6, .pop true 9 7 7,
   .emit true 8, .push false true 6, .pop false 15 4 10, .push true true 9,
   .emit false 12, .pop false 15 13 14, .emit false 12, .emit true 12, .halt]

theorem plus (m k : ℕ) : marks (m + k) = marks m ++ marks k := List.replicate_add m k true

theorem succ (m : ℕ) : marks (m + 1) = true :: marks m := List.replicate_succ

private theorem load (m k : ℕ) (xs : Bits) :
    Steps code ⟨0, marks m ++ false :: xs, marks k, marks k⟩
      ⟨4, xs, marks (m + k), false :: marks (m + k)⟩ (3 * m + 2) := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add]; exact step rfl rfl (step rfl rfl stop)
  | succ m ih =>
    rw [succ, show m + 1 + k = m + (k + 1) by omega, show 3 * (m + 1) + 2 = 3 * m + 2 + 3 by omega]
    have h := ih (k + 1)
    rw [succ] at h
    exact step rfl rfl (step rfl rfl (step rfl rfl h))

private theorem sweep (m k : ℕ) (xs a : Bits) :
    Steps code ⟨6, marks k ++ false :: xs, marks m, marks k ++ a⟩
      ⟨9, marks (m + k) ++ false :: xs, [], marks (m + k) ++ a⟩ (3 * m + 1) := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add]; exact step rfl rfl stop
  | succ m ih =>
    rw [succ, show m + 1 + k = m + (k + 1) by omega, show 3 * (m + 1) + 1 = 3 * m + 1 + 3 by omega]
    have h := ih (k + 1)
    rw [succ] at h
    exact step rfl rfl (step rfl rfl (step rfl rfl h))

private theorem back (m k : ℕ) (xs a : Bits) :
    Steps code ⟨9, marks m ++ false :: xs, marks k, a⟩
      ⟨4, xs, marks (m + k), a⟩ (2 * m + 1) := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add]; exact step rfl rfl stop
  | succ m ih =>
    rw [succ, show m + 1 + k = m + (k + 1) by omega, show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]
    have h := ih (k + 1)
    rw [succ] at h
    exact step rfl rfl (step rfl rfl h)

private theorem repeatRows (m n : ℕ) (xs a : Bits) :
    Steps code ⟨4, marks n ++ false :: xs, marks m, a⟩
      ⟨12, xs, marks m, false :: (marks (m * n) ++ a)⟩ (n * (5 * m + 4) + 2) := by
  induction n generalizing a with
  | zero => rw [Nat.zero_mul, Nat.mul_zero]; exact step rfl rfl (step rfl rfl stop)
  | succ n ih =>
    let v := marks n ++ false :: xs
    have h : Steps code ⟨4, true :: v, marks m, a⟩ ⟨4, v, marks m, marks m ++ a⟩ (5 * m + 4) := by
      rw [show 5 * m + 4 = (3 * m + 1 + (2 * m + 1)) + 2 by omega]
      exact step rfl rfl (step rfl rfl (join (sweep m 0 v a) (back m 0 v _)))
    rw [succ, Nat.succ_mul, Nat.mul_succ, plus, List.append_assoc,
      show n * (5 * m + 4) + (5 * m + 4) + 2 = 5 * m + 4 + (n * (5 * m + 4) + 2) by omega]
    exact join h (ih _)

private theorem copy (x r a : Bits) :
    execute code (2 * x.length + 2) ⟨12, x, r, a⟩ = some (a.reverse ++ x, 2 * x.length + 2) := by
  induction x generalizing a with
  | nil => rw [List.append_nil]; rfl
  | cons b x ih =>
    have h : Steps code ⟨12, b :: x, r, a⟩ ⟨12, x, r, b :: a⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    have he := h (ih _)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at he
    rw [List.length_cons, Nat.mul_succ]
    exact he

def ticks (m n l : ℕ) := 3 * m + 5 * (m * n) + 4 * n + 2 * l + 6

theorem execution (m n : ℕ) (xs : Bits) :
    run code (tape m n xs) (ticks m n xs.length) =
      some (tape m (m * n) xs, ticks m n xs.length) := by
  have h := join (load m 0 (marks n ++ false :: xs)) (repeatRows m n xs (false :: marks m))
  have he := h (copy _ _ _)
  rw [ticks, show 3 * m + 5 * (m * n) + 4 * n + 2 * xs.length + 6 =
    2 * xs.length + 2 + (3 * m + 2 + (n * (5 * m + 4) + 2)) by ring]
  simpa only [tape, marks, List.reverse_cons, List.reverse_append, List.reverse_replicate,
    List.append_assoc, List.singleton_append] using he

def unary (k : ℕ) : BitRoutine :=
  ⟨FrameMachine.code false false UnaryRows.code, fun l ↦ 62 * l + 60 * k + 24,
    ⟨62 * X + C (60 * k) + 24, fun l ↦ by simp⟩⟩

theorem expand (k m : ℕ) (xs : Bits) (h : m ≤ xs.length + k) :
    (unary k).Emits (natural m ++ xs) (marks m ++ false :: xs) := by
  obtain ⟨u, hu, hb⟩ := UnaryRows.linear m
  obtain ⟨t, ht, hc⟩ := FrameMachine.head_run false xs hu
  simp only [FrameMachine.output, Bool.false_eq_true, if_false, List.append_assoc,
    List.singleton_append] at ht
  rw [FramePair.natural_frame]
  refine ⟨_, run_mono ht ?_⟩
  simp only [unary, List.length_append, SystemFrames.frame_length]
  omega

def product : BitRoutine :=
  ⟨code, fun l ↦ 7 * l + 6, ⟨7 * X + 6, fun _ ↦ by simp⟩⟩

theorem counts (m n : ℕ) (xs : Bits) (h : m * n ≤ xs.length) :
    product.Emits (tape m n xs) (tape m (m * n) xs) := by
  refine ⟨_, run_mono (execution m n xs) ?_⟩
  simp only [product, ticks, tape, marks, List.length_append, List.length_cons,
    List.length_replicate]
  omega

def prepare (k : ℕ) := (unary k).tail.seq ((unary 0).seq product)

theorem prepared (k m n : ℕ) (xs : Bits) (hn : n ≤ k)
    (hl : m * n + m ≤ xs.length) :
    (prepare k).Emits (natural m ++ natural n ++ xs) (tape m (m * n) xs) := by
  have hh := BitRoutine.second m.bits (expand k n xs (by omega))
  rw [← FramePair.natural_frame] at hh
  rw [List.append_assoc]
  refine BitRoutine.chain hh (BitRoutine.chain (expand 0 m (marks n ++ false :: xs) ?_)
    (counts m n xs (by omega)))
  rw [List.length_append, List.length_cons]
  omega

end FlatnessBits.QueueCount
