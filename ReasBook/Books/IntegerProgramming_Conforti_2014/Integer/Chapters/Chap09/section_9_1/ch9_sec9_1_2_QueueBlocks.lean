/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueCount

/-! Read two consecutive blocks of signed rational encodings using
only the two counters on the tape. The matrix and the right-hand side
are framed separately. No bits in the remaining path are parsed. -/
namespace FlatnessBits.QueueBlocks
open ProgramChain Binary Polynomial
open QueueCount (marks tape)

def digits (i next : ℕ) : Program :=
  [.pop false 37 (i + 1) (i + 3), .emit true (i + 2), .emit false next,
   .emit true (i + 4), .emit true (i + 5), .pop false 37 (i + 6) (i + 8),
   .emit true (i + 7), .emit false i, .emit true (i + 9), .emit true i]

def code : Program :=
  [.pop false 37 2 1, .push true true 0, .push true false 3, .pop false 37 5 4,
   .push true true 3, .pop true 7 6 8, .emit false 5, .emit false 33,
   .pop false 37 9 10, .emit true 11, .emit true 12, .emit false 13, .emit true 13] ++
   digits 13 23 ++ digits 23 5 ++
   [.pop false 36 34 35, .emit false 33, .emit true 33, .halt]

def tags (xs : Bits) := xs.flatMap fun b ↦ [true, b]

private theorem word (i j : ℕ) (h : (i = 13 ∧ j = 23) ∨ (i = 23 ∧ j = 5))
    (x tail r acc : Bits) :
    Steps code ⟨i, frame x ++ tail, r, acc⟩
      ⟨j, tail, r,(tags (frame x)).reverse ++ acc⟩ (3 * (frame x).length) := by
  induction x generalizing acc with
  | nil =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact step rfl rfl (step rfl rfl (step rfl rfl stop))
  | cons b x ih =>
    have hh : Steps code ⟨i, frame (b :: x) ++ tail, r, acc⟩
        ⟨i, frame x ++ tail, r, b :: true :: true :: true :: acc⟩ 6 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;>
        exact step rfl rfl (step rfl rfl (step rfl rfl
          (step rfl rfl (step rfl rfl (step rfl rfl stop)))))
    have he := join hh (ih _)
    simp only [frame, tags, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.length_cons]
    rw [show 3 * ((frame x).length + 1 + 1) = 6 + 3 * (frame x).length by omega]
    exact he

private theorem entry (q : ℚ) (tail r acc : Bits) :
    Steps code ⟨8, rational q ++ tail, r, acc⟩
      ⟨5, tail, r,(tags (rational q)).reverse ++ acc⟩ (3 * (rational q).length) := by
  let x := q.num.natAbs.bits
  let y := q.den.bits
  let b := decide (q.num < 0)
  have hs : Steps code ⟨8, b :: (frame x ++ (frame y ++ tail)), r, acc⟩
      ⟨13, frame x ++ (frame y ++ tail), r, b :: true :: acc⟩ 3 := by
    generalize b = s
    cases s <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
  have he := join hs (join (word 13 23 (.inl ⟨rfl, rfl⟩) x (frame y ++ tail) r _)
    (word 23 5 (.inr ⟨rfl, rfl⟩) y tail r _))
  have hq : rational q = b :: (frame x ++ frame y) := by
    rw [rational, integer, FramePair.natural_frame, FramePair.natural_frame]; rfl
  rw [hq, List.cons_append, List.append_assoc, List.length_cons, List.length_append,
    show 3 * ((frame x).length + (frame y).length + 1) =
      3 + (3 * (frame x).length + 3 * (frame y).length) by omega]
  simpa only [tags, List.flatMap_cons, List.flatMap_append, List.reverse_append,
    List.append_assoc] using he

def data (qs : List ℚ) := qs.flatMap rational

theorem block (qs : List ℚ) (tail r acc : Bits) :
    Steps code ⟨5, data qs ++ tail, marks qs.length ++ r, acc⟩
      ⟨5, tail, r,(tags (data qs)).reverse ++ acc⟩ (qs.length + 3 * (data qs).length) := by
  induction qs generalizing acc with
  | nil => exact stop
  | cons q qs ih =>
    rw [show data (q :: qs) = rational q ++ data qs from rfl, List.append_assoc,
      List.length_cons, QueueCount.succ, List.cons_append, List.length_append]
    have he := join (entry q (data qs ++ tail) (marks qs.length ++ r) acc) (ih _)
    rw [show qs.length + 1 + 3 * ((rational q).length + (data qs).length) =
      3 * (rational q).length + (qs.length + 3 * (data qs).length) + 1 by omega]
    simp only [tags, List.flatMap_append, List.reverse_append, List.append_assoc]
    exact step rfl rfl he

private theorem loadRhs (m k : ℕ) (tail : Bits) :
    Steps code ⟨0, marks m ++ false :: tail, marks k, []⟩
      ⟨3, tail, false :: marks (m + k), []⟩ (2 * m + 2) := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add]; exact step rfl rfl (step rfl rfl stop)
  | succ m ih =>
    rw [QueueCount.succ, show m + 1 + k = m + (k + 1) by omega,
      show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by omega]
    have h := ih (k + 1)
    rw [QueueCount.succ] at h
    exact step rfl rfl (step rfl rfl h)

private theorem loadMatrix (j k : ℕ) (tail r : Bits) :
    Steps code ⟨3, marks j ++ false :: tail, marks k ++ r, []⟩
      ⟨5, tail, marks (j + k) ++ r, []⟩ (2 * j + 1) := by
  induction j generalizing k with
  | zero => rw [Nat.zero_add]; exact step rfl rfl stop
  | succ j ih =>
    rw [QueueCount.succ, show j + 1 + k = j + (k + 1) by omega,
      show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega]
    have h := ih (k + 1)
    rw [QueueCount.succ] at h
    exact step rfl rfl (step rfl rfl h)

private theorem next (xs r acc : Bits) :
    Steps code ⟨5, xs, false :: r, acc⟩ ⟨5, xs, r, false :: acc⟩ 2 :=
  step rfl rfl (step rfl rfl stop)

private theorem endBlock (xs acc : Bits) :
    Steps code ⟨5, xs, [], acc⟩ ⟨33, xs, [], false :: acc⟩ 2 :=
  step rfl rfl (step rfl rfl stop)

private theorem copy (x a : Bits) :
    execute code (2 * x.length + 2) ⟨33, x, [], a⟩ = some (a.reverse ++ x, 2 * x.length + 2) := by
  induction x generalizing a with
  | nil => rw [List.append_nil]; rfl
  | cons b x ih =>
    have h : Steps code ⟨33, b :: x, [], a⟩ ⟨33, x, [], b :: a⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    have he := h (ih _)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at he
    rw [List.length_cons, Nat.mul_succ]
    exact he

def input (a b : List ℚ) (tail : Bits) :=
  tape b.length a.length (data a ++ (data b ++ tail))

def output (a b : List ℚ) (tail : Bits) :=
  frame (data a) ++ (frame (data b) ++ tail)

def ticks (a b : List ℚ) (tail : Bits) :=
  3 * (a.length + b.length + (data a).length + (data b).length) + 2 * tail.length + 9

theorem execution (a b : List ℚ) (tail : Bits) :
    run code (input a b tail) (ticks a b tail) =
      some (output a b tail, ticks a b tail) := by
  let xs := data a ++ (data b ++ tail)
  have h₁ := join (loadRhs b.length 0 (marks a.length ++ false :: xs))
    (loadMatrix a.length 0 xs (false :: marks b.length))
  have h₂ := join h₁ (block a (data b ++ tail) (false :: marks b.length) [])
  have h₃ := join h₂ (next _ _ _)
  have hb := block b tail [] (false :: ((tags (data a)).reverse ++ []))
  rw [List.append_nil (marks b.length)] at hb
  have h₄ := join h₃ hb
  have he := (join h₄ (endBlock _ _)) (copy _ _)
  unfold ticks
  rw [show 3 * (a.length + b.length + (data a).length + (data b).length) + 2 * tail.length + 9 =
    2 * tail.length + 2 + (2 * b.length + 2 + (2 * a.length + 1) + (a.length + 3 * (data a).length) + 2+
      (b.length + 3 * (data b).length) + 2) by omega]
  simpa only [output, FramePair.frame_eq, tags, List.reverse_cons, List.reverse_append,
    List.reverse_reverse, List.reverse_nil, List.append_assoc, List.singleton_append,
    List.nil_append, List.append_nil] using he

def routine : BitRoutine :=
  ⟨code, fun l ↦ 3 * l + 3, ⟨3 * X + 3, fun l ↦ by simp⟩⟩

theorem emits (a b : List ℚ) (tail : Bits) :
    routine.Emits (input a b tail) (output a b tail) := by
  refine ⟨_, run_mono (execution a b tail) ?_⟩
  simp only [routine, ticks, input, tape, marks, List.length_append, List.length_cons,
    List.length_replicate]
  omega

end FlatnessBits.QueueBlocks
