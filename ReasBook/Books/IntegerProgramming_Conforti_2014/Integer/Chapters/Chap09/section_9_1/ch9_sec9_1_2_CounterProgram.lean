/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CounterBits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Little-endian subtraction of one on the two-stack machine.
No output is committed before finding the first set bit. A nonzero
input keeps its original width, including the high zero bits. -/
namespace FlatnessBits.CounterProgram
open Polynomial
open ProgramChain (Steps step stop)

def code : Program :=
  [.pop false 8 1 2, .push true true 0, .pop true 4 3 3, .emit true 2,
   .emit false 5, .pop false 8 6 7, .emit false 5, .emit true 5, .halt]

def charge : Bits → ℕ → ℕ
  | [], _ => 2
  | true :: xs, k => 2 * xs.length + 5 + 2 * k
  | false :: xs, k => charge xs (k + 1) + 2

def cost (xs : Bits) := charge xs 0

private theorem suffix (xs out : Bits) :
    execute code (2 * xs.length + 2) ⟨5, xs, [], out⟩ =
      some (out.reverse ++ xs, 2 * xs.length + 2) := by
  induction xs generalizing out with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    have h : Steps code ⟨5, b :: xs, [], out⟩ ⟨5, xs, [], b :: out⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    have e := h (ih (b :: out))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at e
    rw [List.length_cons, show 2 * (xs.length + 1) + 2 = 2 * xs.length + 2 + 2 by omega]
    exact e

private theorem borrow (xs : Bits) (k j : ℕ) :
    Steps code ⟨2, xs, List.replicate k true, List.replicate j true⟩
      ⟨5, xs, [], false :: List.replicate (j + k) true⟩ (2 * k + 2) := by
  induction k generalizing j with
  | zero => exact step rfl rfl (step rfl rfl stop)
  | succ k ih =>
    rw [show j + (k + 1) = j + 1 + k by omega, List.replicate_succ,
      show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by omega]
    have h := ih (j + 1)
    rw [List.replicate_succ] at h
    exact step rfl rfl (step rfl rfl h)

private def result (xs : Bits) (k : ℕ) : Bits :=
  ((CounterBits.pred xs).map (List.replicate k true ++ ·)).getD []

private theorem scan (xs : Bits) (k : ℕ) :
    execute code (charge xs k) ⟨0, xs, List.replicate k true, []⟩ =
      some (result xs k, charge xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false =>
      have h : Steps code ⟨0, false :: xs, List.replicate k true, []⟩
          ⟨0, xs, List.replicate (k + 1) true, []⟩ 2 := by
        rw [List.replicate_succ]
        exact step rfl rfl (step rfl rfl stop)
      have e : result (false :: xs) k = result xs (k + 1) := by
        rw [result, result, CounterBits.pred, List.replicate_add]
        cases CounterBits.pred xs <;> simp
      rw [e, charge]
      exact h (ih (k + 1))
    | true =>
      have h : Steps code ⟨0, true :: xs, List.replicate k true, []⟩
          ⟨5, xs, [], false :: List.replicate k true⟩ (2 * k + 2 + 1) := by
        have g := borrow xs k 0
        rw [Nat.zero_add] at g
        exact step rfl rfl g
      have e := h (suffix xs _)
      simp only [List.reverse_cons, List.reverse_replicate, List.append_assoc,
        List.singleton_append] at e
      rw [charge, show 2 * xs.length + 5 + 2 * k = 2 * xs.length + 2 + (2 * k + 2 + 1) by omega]
      exact e

theorem execution (xs : Bits) :
    run code xs (cost xs) = some ((CounterBits.pred xs).getD [], cost xs) := by
  have h : result xs 0 = (CounterBits.pred xs).getD [] := by
    rw [result]
    cases CounterBits.pred xs <;> rfl
  rw [← h]
  exact scan xs 0

theorem bound (xs : Bits) (k : ℕ) : charge xs k ≤ 4 * xs.length + 2 * k + 2 := by
  induction xs generalizing k with
  | nil => simp [charge]
  | cons b xs ih =>
    have := ih (k + 1)
    cases b <;> rw [charge, List.length_cons] <;> omega

def routine : BitRoutine :=
  ⟨code, fun n ↦ 4 * n + 2, ⟨4 * X + 2, fun n ↦ by
    simp only [eval_mul, eval_add, eval_X, eval_ofNat]⟩⟩

theorem measured (xs : Bits) :
    run code xs (4 * xs.length + 2) = some ((CounterBits.pred xs).getD [], cost xs) :=
  run_mono (execution xs) (by simpa [cost] using bound xs 0)

theorem emits (xs : Bits) : routine.Emits xs ((CounterBits.pred xs).getD []) :=
  ⟨_, measured xs⟩

end FlatnessBits.CounterProgram
