/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_remark_7_25.Dual

/-! Two uniform bounds. Whole rows have size polynomial in dimension plus
the generator size. Entry sizes alone require only the generator size. -/
namespace Remark725
open EncodingSize EllipsoidCut EllipsoidCut.Grid EllipsoidCut.Grid.Truncate
open EllipsoidCut.Grid.Homogeneous
open FixedQuery (realVec)
open scoped Matrix

variable {n k t L : ℕ} {v : Fin k → Vec n} {r : Fin t → Vec n}

lemma tests_size (hv : ∀ i, rationalVector (v i) ≤ L) (hr : ∀ i, rationalVector (r i) ≤ L) :
    ∀ i j, rational (tests v r i j) ≤ L+3 := by
  intro i j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [tests,Matrix.of_apply,Fin.append_left]
    refine (coord_bits _ j).trans ?_
    rw [lift_bits,show rational 1 = 3 by decide,add_comm]
    exact Nat.add_le_add_right (hv l) _
  · simp only [tests,Matrix.of_apply,Fin.append_right]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact (show rational 0 ≤ 3 by decide).trans (Nat.le_add_left _ _)
    | succ j =>
      rw [Fin.cons_succ]
      exact (coord_bits _ j).trans ((hr l).trans (Nat.le_add_right _ _))

/-- The polynomial is chosen before the dimension, both list lengths and all data. -/
theorem short_rows :
    ∃ π : Polynomial ℕ, ∀ {n k t L : ℕ} (v : Fin k → Vec n) (r : Fin t → Vec n),
      (∀ i, rationalVector (v i) ≤ L) → (∀ i, rationalVector (r i) ≤ L) →
      ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
        hull v r = rational_matrix_polyhedron A b ∧
        ∀ i, rationalVector (A i) + rational (b i) ≤ π.eval (n+L) := by
  obtain ⟨π,hπ⟩ := bounded_generators
  refine ⟨π.comp (Polynomial.X + 29),?_⟩
  intro n k t L v r hv hr
  obtain ⟨hu,hb⟩ := entries (b:=0) (tests_size hv hr)
    (fun _ => (show rational 0 ≤ 3 by decide).trans (Nat.le_add_left _ _)) 0
  have hs := Truncate.bounded (rational_matrix_polyhedron (tests v r) 0) 0
  rw [region_eq] at hs
  obtain ⟨m,w,e,hw,_⟩ := hπ _ _ _ hu hb hs
  refine ⟨m,_,_,rows_exact (v:=v) (r:=r) (w:=w) ((region_eq _ _ _).trans e),fun i => ?_⟩
  change rationalVector (tail (w i)) + rational (-w i 0) ≤ _
  rw [Cell.neg_size,add_comm,← split_bits,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_ofNat]
  exact (hw i).trans (poly_mono π (by omega))

lemma dim_le_size (x : Vec n) : n ≤ rationalVector x := by
  calc
    n = ∑ _ : Fin n, 1 := by simp
    _ ≤ rationalVector x := Finset.sum_le_sum fun i _ => by rw [rational_eq]; omega

/-- No restriction on the input dimension here. A listed point pays for
the dimension. If there are no points, one constant contradiction suffices. -/
theorem short_entries :
    ∃ π : Polynomial ℕ, ∀ {n k t L : ℕ} (v : Fin k → Vec n) (r : Fin t → Vec n),
      (∀ i, rationalVector (v i) ≤ L) → (∀ i, rationalVector (r i) ≤ L) →
      ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
        hull v r = rational_matrix_polyhedron A b ∧
        (∀ i j, rational (A i j) ≤ π.eval L) ∧ ∀ i, rational (b i) ≤ π.eval L := by
  obtain ⟨π,hπ⟩ := short_rows
  refine ⟨π.comp (Polynomial.X + Polynomial.X) + 3,?_⟩
  intro n k t L v r hv hr
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_comp,Polynomial.eval_X]
  by_cases hk : k = 0
  · subst k
    refine ⟨1,0,fun _ => -1,?_,fun _ _ => ?_,fun _ => ?_⟩
    · ext x
      simp [hull,mem_rational_matrix_polyhedron]
      intro h
      have := h 0
      norm_num at this
    · exact (show rational 0 ≤ 3 by decide).trans (Nat.le_add_left _ _)
    · exact (show rational (-1) ≤ 3 by decide).trans (Nat.le_add_left _ _)
  have hn := (dim_le_size _).trans (hv ⟨0,Nat.pos_of_ne_zero hk⟩)
  obtain ⟨m,A,b,e,w⟩ := hπ v r hv hr
  have h (i) := (w i).trans ((poly_mono π (Nat.add_le_add_right hn L)).trans
    (Nat.le_add_right _ 3))
  exact ⟨m,A,b,e,fun i j => (coord_bits _ j).trans ((Nat.le_add_right _ _).trans (h i)),
    fun i => (Nat.le_add_left _ _).trans (h i)⟩

end Remark725
