/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_proposition_2_29.Boundary

/-! A 3-dimensional parity tetrahedron distinguishes 2^(n-1) from the
larger readings 2^n - 1 and 2*n - 1 of flattened text. -/
namespace Parity228
open Matrix Finset

noncomputable def tetra : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1,-1,-1; -1,1,-1; -1,-1,1; 1,1,1]
noncomputable def rhs : Fin 4 → ℝ := ![0,0,0,2]

lemma rows (x : Fin 3 → ℝ) :
    x ∈ polyhedron_le_set tetra rhs ↔
      x 0 ≤ x 1+x 2 ∧ x 1 ≤ x 0+x 2 ∧ x 2 ≤ x 0+x 1 ∧ x 0+x 1+x 2 ≤ 2 := by
  rw [mem_polyhedron_le_set_iff]
  constructor
  · intro h
    have a := h 0
    have b := h 1
    have c := h ⟨2,by decide⟩
    have d := h ⟨3,by decide⟩
    norm_num [tetra,rhs,mulVec,dotProduct,Fin.sum_univ_succ] at a b c d
    exact ⟨by linarith!,by linarith!,by linarith!,by linarith!⟩
  · rintro ⟨a,b,c,d⟩ i
    fin_cases i <;> norm_num [tetra,rhs,mulVec,dotProduct,Fin.sum_univ_succ] <;> linarith!

lemma binary_of_lattice (x : Fin 3 → ℝ)
    (h : x ∈ pure_integer_points (polyhedron_le_set tetra rhs)) : x ∈ zero_one_cube 3 := by
  obtain ⟨e,k⟩ := mem_pure_integer_points_iff.mp h
  obtain ⟨a,b,c,d⟩ := (rows x).mp e
  obtain ⟨z,hz⟩ := mem_integerVectors_iff.mp k
  apply mem_zero_one_cube_iff.mpr
  intro i
  have bound : 0 ≤ x i ∧ x i ≤ 1 := by fin_cases i <;> constructor <;> norm_num <;> linarith!
  rw [hz,Function.comp_apply] at bound ⊢
  norm_cast at bound ⊢
  omega

lemma tetra_even (x : Fin 3 → ℝ) (hx : x ∈ zero_one_cube 3) :
    x ∈ polyhedron_le_set tetra rhs ↔ Even ((univ.filter fun i => x i = 1).card) := by
  have h := mem_zero_one_cube_iff.mp hx
  rw [rows,Finset.card_filter,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change _ ↔ Even ((if x 0 = 1 then 1 else 0 : ℕ) +
    ((if x 1 = 1 then 1 else 0 : ℕ) + (if x 2 = 1 then 1 else 0 : ℕ)))
  rcases h 0 with h0|h0 <;> rcases h 1 with h1|h1 <;> rcases h 2 with h2|h2 <;>
    norm_num [h0,h1,h2]

theorem tetra_exact : Exact tetra rhs := by
  ext x
  constructor
  · intro h
    have hx := binary_of_lattice x h
    exact ⟨hx,(tetra_even _ hx).mp (mem_pure_integer_points_iff.mp h).1⟩
  · rintro ⟨hx,he⟩
    refine mem_pure_integer_points_iff.mpr ⟨(tetra_even _ hx).mpr he,?_⟩
    refine mem_integerVectors_iff_forall.mpr ?_
    intro i
    rcases mem_zero_one_cube_iff.mp hx i with hi|hi
    · exact ⟨0,by simp [hi]⟩
    · exact ⟨1,by simp [hi]⟩

theorem separated :
    ∃ (A : Matrix (Fin 4) (Fin 3) ℝ) (b : Fin 4 → ℝ), Exact A b ∧
      (2:ℕ)^(3-1) = 4 ∧ 4 < (2:ℕ)^3-1 ∧ 4 < 2*3-1 :=
  ⟨tetra,rhs,tetra_exact,by decide⟩

end Parity228
