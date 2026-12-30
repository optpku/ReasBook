/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoxAdapter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BinaryClock
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LengthTape

/-! Exercise 9.10. One finite program per dimension reads only the
canonical system and outputs the entire bounded system. Its exponent
is exactly the witness bound of Corollary 4.37 used in BoxReduction. -/
namespace FlatnessBits.BoxProgram
open Polynomial BranchSearch BranchSearch.BoxReduction
open BitRoutine (chain dup second)

def coefficients : List ℕ :=
  [0, 19246805634284, 67142082327881, 103552383942000, 95719533757400,
   60037819877000, 27282997624320, 9333788282320, 2459749421200, 505749247200,
   81533887600, 10284563920, 1005304320, 74707400, 4082600, 154800, 3640, 40]

theorem formula (x : ℕ) : ClockDigits.value coefficients x = Explicit.blockBound x := by
  simp only [coefficients, ClockDigits.value, Explicit.blockBound, Explicit.vertexBound,
    Explicit.linearBound]
  ring

def power : BitRoutine :=
  ⟨[.emit false 1, .pop false 4 2 2, .emit true 3, .emit false 1, .emit true 5, .emit true 6,
    .emit false 7, .emit true 8, .emit true 9, .emit false 10, .halt], fun l ↦ 3 * l + 9,
   ⟨3 * X + 9, fun _ ↦ by simp⟩⟩

private theorem digits (k : ℕ) (acc : Bits) :
    execute power.code (3 * k + 8) ⟨1, List.replicate k true, [], acc⟩ =
      some (acc.reverse ++ (natural (2^k) ++ natural 1), 3 * k + 8) := by
  induction k generalizing acc with
  | zero =>
    change some ((false :: true :: true :: false :: true :: true :: acc).reverse, 8) = _
    simp only [List.reverse_cons, List.append_assoc]
    rfl
  | succ k ih =>
    have h : ProgramChain.Steps power.code ⟨1, true :: List.replicate k true, [], acc⟩
        ⟨1, List.replicate k true, [], false :: true :: acc⟩ 3 :=
      ProgramChain.step (i := .pop false 4 2 2) rfl rfl
        (ProgramChain.step (i := .emit true 3) rfl rfl
          (ProgramChain.step (i := .emit false 1) rfl rfl ProgramChain.stop))
    have eq : natural (2^(k + 1)) = true :: false :: natural (2^k) := by
      simp [natural, pow_succ', Nat.bit0_bits _ (by positivity : (2:ℕ)^k ≠ 0)]
    rw [eq, List.replicate_succ, show 3 * (k + 1) + 8 = 3 * k + 8 + 3 by omega]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append]
      using h (ih _)

theorem power_spec (k : ℕ) :
    power.Emits (List.replicate k true) (rational (Int.ofNat (2^k) : ℚ)) := by
  have e : rational (Int.ofNat (2^k) : ℚ) = false :: (natural (2^k) ++ natural 1) := by
    simp [rational, integer]
  have hs : ProgramChain.Steps power.code ⟨0, List.replicate k true, [], []⟩
      ⟨1, List.replicate k true, [], [false]⟩ 1 :=
    ProgramChain.step (i := .emit false 1) rfl rfl ProgramChain.stop
  rw [e]
  refine ⟨3 * k + 9, ?_⟩
  rw [List.length_replicate]
  exact hs (digits k _)

def marks : BitRoutine :=
  ⟨LengthTape.code, fun l ↦ 2 * l + 2, ⟨2 * X + 2, fun _ ↦ by simp⟩⟩

def bound (n : ℕ) := marks.seq ((BinaryClock.add (n + n)).seq
  ((BinaryClock.compile coefficients).seq power))

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem bound_spec : (bound n).Emits (system A b) (rational (radius A b : ℚ)) := by
  let s := rational_linear_system_encoding_size A b
  have hm : marks.Emits (system A b) (List.replicate s true) := ⟨_, LengthTape.measured A b⟩
  have he := BinaryClock.generates coefficients
    (List.replicate s true ++ List.replicate (n + n) true)
  rw [List.length_append, List.length_replicate, List.length_replicate, Nat.add_comm s, formula] at he
  exact chain hm (chain (BinaryClock.append _ _) (chain he (power_spec _)))

def routine (n : ℕ) :=
  BitRoutine.duplicate.seq ((bound n).tail.seq (BoxAdapter.routine n))

theorem emits : (routine n).Emits (system A b) (system (matrix A) (boundedRhs A b)) :=
  chain (dup _) (chain (second _ (bound_spec A b)) (BoxAdapter.emits A b _))

theorem textbook (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    ∃ t, run (routine n).code (system U v) ((routine n).fuel (system U v).length) =
        some (system (matrix U) (boundedRhs U v), t) ∧
      (system (matrix U) (boundedRhs U v)).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p, hp⟩ := BitRoutine.textbook (routine n) n
  exact ⟨p, fun U v ↦ hp U v _ (emits U v)⟩

/-- This reduction preserves existence, and every integer point returned
by the bounded subproblem is already a point of the original system. -/
theorem reduction (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    ∃ (B : Matrix (Fin (m + (n + n))) (Fin n) ℚ) (w : Fin (m + (n + n)) → ℚ) (t : ℕ),
      run (routine n).code (system U v) ((routine n).fuel (system U v).length) =
        some (system B w, t) ∧
      (system B w).length < t ∧ t ≤ p.eval (rational_linear_system_encoding_size U v) ∧
      IsCompact (rational_matrix_polyhedron B w) ∧
      rational_matrix_polyhedron B w ⊆ rational_matrix_polyhedron U v ∧
      (contains_integral_point (rational_matrix_polyhedron B w) ↔
        contains_integral_point (rational_matrix_polyhedron U v)) := by
  obtain ⟨p, hp⟩ := textbook n
  refine ⟨p, ?_⟩
  intro m U v
  obtain ⟨t, ht, hl, hb⟩ := hp U v
  exact ⟨matrix U, boundedRhs U v, t, ht, hl, hb, BoxReduction.compact U v _,
    BoxReduction.original U v _, BoxReduction.feasible_iff U v⟩

end FlatnessBits.BoxProgram
