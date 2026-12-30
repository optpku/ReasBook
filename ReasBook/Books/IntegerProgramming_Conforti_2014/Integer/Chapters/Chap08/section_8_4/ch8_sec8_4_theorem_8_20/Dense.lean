/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Jobs
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedChapterNine

namespace CuttingStockProblem.Cells820.Dense
variable {I : Type} {n : ℕ}

abbrev Row (I : Type) := (I → ℤ) × ℤ
def total [Fintype I] (a : I → ℤ) (x : I → ℕ) := ∑ i, a i * x i
def holds [Fintype I] (rs : List (Row I)) (x : I → ℕ) :=
  ∀ r ∈ rs, total r.1 x ≤ r.2

def both (a : I → ℤ) (b : ℤ) : List (Row I) := [(a,b),(fun i => -a i,-b)]

@[simp] theorem holds_both [Fintype I] (a : I → ℤ) (b : ℤ) (x : I → ℕ) :
    holds (both a b) x ↔ total a x = b := by
  rw [le_antisymm_iff]
  simp [holds,both,total,Finset.sum_neg_distrib]

@[simp] theorem holds_append [Fintype I] (u v : List (Row I)) (x : I → ℕ) :
    holds (u ++ v) x ↔ holds u x ∧ holds v x := by
  simp [holds,or_imp,forall_and]

@[simp] theorem holds_many [Fintype I] {k : ℕ} (a : Fin k → List (Row I)) (x : I → ℕ) :
    holds ((List.finRange k).flatMap a) x ↔ ∀ j, holds (a j) x := by
  simp only [holds,List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · exact fun h j r hr => h r ⟨j,hr⟩
  · rintro h r ⟨j,hj⟩
    exact h j r hj

def A (e : I ≃ Fin n) (rs : List (Row I)) :
    Matrix (Fin n ⊕ Fin rs.length) (Fin n) ℚ := Matrix.of fun i j =>
  match i with
  | .inl k => if j = k then -1 else 0
  | .inr k => ((rs.get k).1 (e.symm j) : ℚ)

def mat (e : I ≃ Fin n) (rs : List (Row I)) :
    Matrix (Fin (n+rs.length)) (Fin n) ℚ :=
  Matrix.of fun i j => A e rs (finSumFinEquiv.symm i) j

def rhs (n : ℕ) (rs : List (Row I)) (i : Fin (n+rs.length)) : ℚ :=
  Sum.elim (fun _ : Fin n => 0) (fun k => ((rs.get k).2 : ℚ)) (finSumFinEquiv.symm i)

def K (e : I ≃ Fin n) (rs : List (Row I)) :=
  rational_matrix_polyhedron (mat e rs) (rhs n rs)

theorem member [Fintype I] (e : I ≃ Fin n) (rs : List (Row I)) (z : Fin n → ℤ) :
    Int.cast ∘ z ∈ K e rs ↔
      (∀ i, 0 ≤ z i) ∧ ∀ r ∈ rs, ∑ i, r.1 i * z (e i) ≤ r.2 := by
  unfold K rational_matrix_polyhedron
  rw [mem_polyhedron_le_set_iff, Pi.le_def, ← finSumFinEquiv.forall_congr_right]
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,mat,Matrix.of_apply,
    rhs,Equiv.symm_apply_apply,Sum.forall,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    Rat.coe_castHom,A]
  constructor
  · rintro ⟨hu,hv⟩
    constructor
    · intro i
      simpa [apply_ite Rat.cast,ite_mul] using hu i
    · intro r hr
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
      subst r
      have hh := hv i
      rw [← Equiv.sum_comp e] at hh
      simp only [Equiv.symm_apply_apply,Rat.cast_intCast] at hh
      exact_mod_cast hh
  · rintro ⟨hu,hv⟩
    constructor
    · intro i
      simpa [apply_ite Rat.cast,ite_mul] using hu i
    · intro i
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply,Rat.cast_intCast]
      exact_mod_cast hv _ (rs.get_mem i)

theorem feasible [Fintype I] (e : I ≃ Fin n) (rs : List (Row I)) :
    contains_integral_point (K e rs) ↔ ∃ x, holds rs x := by
  rw [contains_integral_point_iff]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hn,hh⟩ := (member e rs z).mp hz
    refine ⟨fun i => (z (e i)).toNat,fun r hr => ?_⟩
    simpa only [total, Int.toNat_of_nonneg (hn _)] using hh r hr
  · rintro ⟨x,hx⟩
    refine ⟨fun j => x (e.symm j), (member e rs _).mpr ⟨fun _ => by simp,?_⟩⟩
    simpa [holds,total] using hx

end CuttingStockProblem.Cells820.Dense
