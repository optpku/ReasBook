/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AttachWord
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectionExtrema

/-! The dimension fixes the finite menu of objectives. Compile each
coordinate or the zero objective into the graph generator, including
the work needed to prepare and move the framed direction word. -/
namespace FlatnessBits.ObjectiveGraph
open Polynomial Binary
variable {m n : ℕ}

def direction : Option (Fin n) → Fin n → ℤ
  | none => 0
  | some j => Pi.single j 1

def word (j : Option (Fin n)) := frame (vector (direction j))

def routine (j : Option (Fin n)) :=
  (AttachWord.routine (word j)).seq (DirectionBits.routine n)

theorem emits (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Option (Fin n)) :
    (routine j).Emits (system A b) (DirectionBits.encoded A b (direction j)) :=
  BitRoutine.chain (AttachWord.emits _ _) (DirectionBits.emits _ _ _)

theorem size (j : Option (Fin n)) :
    EncodingSize.integerVector (direction j) ≤ n*2 := by
  cases j with
  | some i => exact WordBounded.single_size i
  | none =>
    rw [EncodingSize.integerVector_eq_sum]
    calc
      _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun _ _ ↦ by
        change EncodingSize.integer (0 : ℤ) ≤ 2
        decide
      _ = _ := by simp

theorem word_length (j : Option (Fin n)) : (word j).length ≤ 8*n+1 := by
  rw [word,SignedSum.frame_size,DirectionBits.length]
  have := size j
  omega

theorem uniform (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (j : Option (Fin n)) (x : ℕ),
    (routine j).fuel x ≤ p.eval x := by
  obtain ⟨p,hp⟩ := (DirectionBits.routine n).polynomial
  refine ⟨ProgramChain.budget (C (8*n+1)+2*X+2) p,?_⟩
  intro j x
  have he : (AttachWord.routine (word j)).fuel x ≤
      (C (8*n+1)+2*X+2 : Polynomial ℕ).eval x := by
    rw [eval_add,eval_add,eval_C,eval_mul,eval_ofNat,eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (word_length j) _) _
  rw [ProgramChain.budget_eval,routine,BitRoutine.seq]
  simp only [← hp]
  exact Nat.add_le_add_right (Nat.add_le_add (evalMono _ he) (ProgramChain.allowance_mono he)) _

theorem textbook (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Option (Fin n)), ∃ t,
    IndexedCode.compute (routine j) (system A b) =
      some (DirectionBits.encoded A b (direction j),t) ∧
    (DirectionBits.encoded A b (direction j)).length < t ∧
    t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := uniform n
  refine ⟨p.comp (5*X+C (2*n.size+2)),?_⟩
  intro m A b j
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (emits A b j)
  refine ⟨t,ht,hl,hb.trans ((hp j _).trans ?_)⟩
  rw [eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_C,← Nat.add_assoc]
  exact evalMono p (size_bounds A b).2

end FlatnessBits.ObjectiveGraph
