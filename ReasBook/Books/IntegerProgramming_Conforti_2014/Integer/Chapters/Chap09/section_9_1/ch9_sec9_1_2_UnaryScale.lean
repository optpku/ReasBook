/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Multiply a unary accumulator by the unary argument, preserving the
argument. Every pass copies the argument back to the right stack. The
delimiter on the left shields the unread accumulator during the pass. -/
namespace FlatnessBits.UnaryScale
open Polynomial
open ProgramChain (Steps step join stop)

def pair (n a : ℕ) : Bits := List.replicate n true ++ false :: List.replicate a true

def code : Program :=
  [.pop false 11 3 1, .push true true 2, .emit true 0, .emit false 4,
   .pop false 11 11 5, .push false false 6, .pop true 9 9 7, .push false true 8,
   .emit true 6, .pop false 11 4 10, .push true true 9, .halt]

def cost (n a : ℕ) := 3 * n + 2 + a * (5 * n + 4) + 2

private def ones (n : ℕ) : Bits := List.replicate n true

private theorem inc (n : ℕ) : ones (n + 1) = true :: ones n :=
  List.replicate_succ

private theorem save (n a k : ℕ) :
    Steps code ⟨0, pair n a, ones k, ones k⟩
      ⟨4, ones a, ones (k + n), false :: ones (k + n)⟩ (3 * n + 2) := by
  induction n generalizing k with
  | zero => exact step rfl rfl (step rfl rfl stop)
  | succ n ih =>
    rw [show pair (n + 1) a = true :: pair n a by simp [pair, List.replicate_succ],
      show k + (n + 1) = k + 1 + n by omega, show 3 * (n + 1) + 2 = 3 * n + 2 + 3 by omega]
    have h := ih (k + 1)
    rw [inc] at h
    exact step rfl rfl (step rfl rfl (step rfl rfl h))

private theorem copy (n a k : ℕ) (out : Bits) :
    Steps code ⟨6, pair k a, ones n, ones k ++ out⟩
      ⟨9, pair (k + n) a, [], ones (k + n) ++ out⟩ (3 * n + 1) := by
  induction n generalizing k with
  | zero => exact step rfl rfl stop
  | succ n ih =>
    rw [inc, show k + (n + 1) = k + 1 + n by omega, show 3 * (n + 1) + 1 = 3 * n + 1 + 3 by omega]
    have h := ih (k + 1)
    rw [show pair (k + 1) a = true :: pair k a by simp [pair, List.replicate_succ], inc] at h
    exact step rfl rfl (step rfl rfl (step rfl rfl h))

private theorem restore (n a k : ℕ) (out : Bits) :
    Steps code ⟨9, pair n a, ones k, out⟩
      ⟨4, ones a, ones (k + n), out⟩ (2 * n + 1) := by
  induction n generalizing k with
  | zero => exact step rfl rfl stop
  | succ n ih =>
    rw [show pair (n + 1) a = true :: pair n a by simp [pair, List.replicate_succ],
      show k + (n + 1) = k + 1 + n by omega, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega]
    have h := ih (k + 1)
    rw [inc] at h
    exact step rfl rfl (step rfl rfl h)

private theorem pass (n a : ℕ) (out : Bits) :
    Steps code ⟨4, ones (a + 1), ones n, out⟩
      ⟨4, ones a, ones n, ones n ++ out⟩ (5 * n + 4) := by
  have h := copy n a 0 out
  have g := restore n a 0 (ones n ++ out)
  rw [Nat.zero_add] at h g
  rw [inc, show 5 * n + 4 = (3 * n + 1) + (2 * n + 1) + 2 by omega]
  exact step rfl rfl (step rfl rfl (join h g))

private theorem repeatPass (n a : ℕ) (out : Bits) :
    Steps code ⟨4, ones a, ones n, out⟩
      ⟨4, [], ones n, ones (n * a) ++ out⟩ (a * (5 * n + 4)) := by
  induction a generalizing out with
  | zero => rw [Nat.zero_mul, Nat.mul_zero]; exact stop
  | succ a ih =>
    rw [Nat.succ_mul a, Nat.add_comm (a * (5 * n + 4)), Nat.mul_succ n a]
    have he : ones (n * a + n) = ones (n * a) ++ ones n := List.replicate_add _ _ _
    rw [he, List.append_assoc]
    exact join (pass n a out) (ih _)

theorem execution (n a : ℕ) :
    run code (pair n a) (cost n a) = some (pair n (n * a), cost n a) := by
  have h := save n a 0
  rw [Nat.zero_add] at h
  have he : execute code 2 ⟨4, [], ones n, ones (n * a) ++ false :: ones n⟩ =
      some (pair n (n * a), 2) := by
    change some ((ones (n * a) ++ false :: ones n).reverse, 2) = _
    simp [ones, pair]
  rw [cost, Nat.add_comm _ 2]
  exact join h (repeatPass n a _) he

def fuel (s : ℕ) := 3 * s + 2 + s * (5 * s + 4) + 2

theorem measured (n a : ℕ) : run code (pair n a) (fuel (pair n a).length) =
    some (pair n (n * a), cost n a) := by
  refine run_mono (execution n a) ?_
  have hn : n ≤ (pair n a).length := by simp [pair]
  have ha : a ≤ (pair n a).length := by simp [pair]; omega
  unfold cost fuel
  have h := Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hn) 4)
  omega

def routine : BitRoutine :=
  ⟨code, fuel, ⟨3 * X + 2 + X * (5 * X + 4) + 2, fun s ↦ by
    simp only [fuel, eval_mul, eval_add, eval_X, eval_ofNat]⟩⟩

theorem emits (n a : ℕ) : routine.Emits (pair n a) (pair n (n * a)) := ⟨_, measured n a⟩

theorem certified : ∃ p : Polynomial ℕ, ∀ n a, ∃ t,
    FlatnessBits.run code (pair n a) (p.eval (pair n a).length) = some (pair n (n * a), t) := by
  obtain ⟨p, hp⟩ := routine.polynomial
  refine ⟨p, fun n a ↦ ?_⟩
  rw [hp]
  exact emits n a

end FlatnessBits.UnaryScale
