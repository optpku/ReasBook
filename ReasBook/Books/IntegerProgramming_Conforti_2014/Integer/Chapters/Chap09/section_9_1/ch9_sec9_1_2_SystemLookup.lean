/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemOffsets

/-! The tag selects an entry of A or b. Both addresses and both dimensions
are input data. No upper bound on either dimension occurs in the code. -/
namespace FlatnessBits.SystemLookup
open Polynomial FieldOffset SystemOffsets
attribute [local irreducible] FieldOffset.cell FieldOffset.offset
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m)

def routine := FieldBranch.branch cell offset

def input : Option (Fin n) → Bits
  | some j => false :: query j.val i.val (system A b)
  | none => true :: (natural i.val ++ system A b)

def value : Option (Fin n) → ℚ
  | some j => A i j
  | none => b i

theorem emits (j : Option (Fin n)) :
    routine.Emits (input A b i j) (rational (value A b i j)) := by
  cases j with
  | some j => exact FieldBranch.selected cell offset false (matrix A b i j)
  | none => exact FieldBranch.selected cell offset true (rhs A b i)

theorem lengths (j : Option (Fin n)) :
    (input A b i j).length ≤ 11 * rational_linear_system_encoding_size A b + 5 := by
  have hm : m ≤ rational_linear_system_encoding_size A b :=
    (vector_size_ge b).trans (Nat.le_add_left _ _)
  have hn : n ≤ rational_linear_system_encoding_size A b := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      unfold rational_linear_system_encoding_size rational_matrix_encoding_size
      rw [Fin.sum_univ_succ]
      have := vector_size_ge (A 0)
      omega
  have sz (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have h := (size_bounds A b).2
  have hi := sz i.val
  have hd := sz n
  cases j with
  | none =>
    rw [input,List.length_cons,List.length_append,natural_length]
    omega
  | some j =>
    have hj := sz j.val
    simp only [input,query,List.length_cons,List.length_append,natural_length]
    omega

theorem measured : ∃ p : Polynomial ℕ, ∀ {r d : ℕ} (U : Matrix (Fin r) (Fin d) ℚ)
    (v : Fin r → ℚ) (k : Fin r) (j : Option (Fin d)), ∃ t,
    IndexedCode.compute routine (input U v k j) = some (rational (value U v k j),t) ∧
    (rational (value U v k j)).length < t ∧
    t ≤ p.eval (rational_linear_system_encoding_size U v) ∧
    ∀ f, IndexedCode.evalCode routine.code (input U v k j) f =
      if t ≤ f then some (rational (value U v k j),t) else none := by
  obtain ⟨q,hq⟩ := routine.polynomial
  refine ⟨q.comp (11 * X + 5),?_⟩
  intro r d U v k j
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (emits U v k j)
  refine ⟨t,ht,hl,hb.trans ?_,?_⟩
  · rw [← hq,eval_comp,eval_add,eval_mul,eval_ofNat,eval_ofNat,eval_X]
    exact evalMono q (lengths U v k j)
  · intro f
    rw [IndexedCode.compute,IndexedCode.exact_run] at ht
    rw [IndexedCode.exact_run]
    exact ChapterNineCost.single ht f

end FlatnessBits.SystemLookup
