/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowLcm

namespace FlatnessBits.RowClear
open Binary BitRoutine RowArithmetic RowDigit RowLcm Polynomial
attribute [local irreducible] RowDivide.quot common mul
variable {n : ℕ}

def read : (n : ℕ) → Fin n → BitRoutine
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases front (fun j => (rest n).seq (read n j)) i

theorem read_ok (v : Fin n → ℚ) (i : Fin n) :
    (read n i).Emits (rationals v) (rational (v i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simpa only [read,Fin.cases_zero] using RowLcm.first v
    | succ j =>
      rw [read,Fin.cases_succ]
      exact chain (remaining v) (ih (Fin.tail v) j)

def cell (i : Fin n) :=
  mul ((combine (common n) ((read n i).seq den)).seq RowDivide.quot) ((read n i).seq num)

theorem formula (v : Fin n → ℚ) (i : Fin n) :
    common_denominator_scaled_vector v i =
      ((rational_vector_common_denominator v / (v i).den : ℕ) : ℤ) * (v i).num := by
  have h := congrFun (common_denominator_scaled_vector_eq_smul v) i
  simp only [Pi.smul_apply,smul_eq_mul] at h
  apply (Int.cast_injective (α := ℚ))
  rw [h,Int.cast_mul,Int.cast_natCast,← Rat.den_mul_eq_num,← mul_assoc,
    ← Nat.cast_mul,Nat.div_mul_cancel (dvd_rational_vector_common_denominator v i)]

theorem cell_ok (v : Fin n → ℚ) (i : Fin n) :
    (cell i).Emits (rationals v) (integer (common_denominator_scaled_vector v i)) := by
  rw [formula]
  have h := read_ok v i
  exact multiplied (chain (paired (RowLcm.emits v) (chain h (denominator _)))
    (RowDivide.quotient _ _ (v i).den_pos.ne')) (chain h (numerator _))

def routine (n : ℕ) := gather cell (List.ofFn (id : Fin n → Fin n))

theorem corrected (v : Fin n → ℚ) :
    (routine n).Emits (rationals v) (vector (common_denominator_scaled_vector v)) := by
  have h := gathered cell (integer ∘ common_denominator_scaled_vector v)
    (List.ofFn (id : Fin n → Fin n)) (cell_ok v)
  have eq : List.ofFn (common_denominator_scaled_vector v) =
      (List.ofFn (id : Fin n → Fin n)).map (common_denominator_scaled_vector v) := by
    rw [List.map_ofFn]
    rfl
  rw [vector,eq,List.flatMap_map]
  exact h

theorem clears (n : ℕ) : RowLabels.Clears n (routine n) := fun v _ => corrected v

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ v : Fin n → ℚ, ∃ t,
    IndexedCode.compute (routine n) (rationals v) =
      some (vector (common_denominator_scaled_vector v),t) ∧
    (vector (common_denominator_scaled_vector v)).length < t ∧
    t ≤ p.eval (EncodingSize.rationalVector v) := by
  obtain ⟨p,hp⟩ := (routine n).polynomial
  refine ⟨p.comp (3*X),?_⟩
  intro v
  obtain ⟨t,h,hl,ht⟩ := BitRoutine.measured (corrected v)
  refine ⟨t,by rw [IndexedCode.compute,IndexedCode.exact_run]; exact h,hl,ht.trans ?_⟩
  rw [← hp,rationals_length,eval_comp,eval_mul,eval_ofNat,eval_X]
  exact evalMono _ (by have := (RowScale.bounds v).2.2; omega)

end FlatnessBits.RowClear
