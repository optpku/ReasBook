/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7

/-! Rational graph augmentation for the directional projection in Exercise 9.10.
With coordinates (t,x), the first two rows enforce t = dᵀx. -/
open scoped Matrix

namespace FlatnessBits.Graph

variable {m n : ℕ}

def mat (A : Matrix (Fin m) (Fin n) ℚ) (d : Fin n → ℤ) :
    Matrix (Fin (m + 2)) (Fin (n + 1)) ℚ :=
  Matrix.of <| Fin.cons (Fin.cons 1 (fun j ↦ -(d j : ℚ)))
    (Fin.cons (Fin.cons (-1) (fun j ↦ (d j : ℚ))) (fun i ↦ Fin.cons 0 (A i)))

def rhs (b : Fin m → ℚ) : Fin (m + 2) → ℚ := Fin.cons 0 (Fin.cons 0 b)

theorem mem_cons (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)
    (t : ℝ) (x : Fin n → ℝ) :
    Fin.cons t x ∈ rational_matrix_polyhedron (mat A d) (rhs b) ↔
      t = integral_direction_linear_form d x ∧ x ∈ rational_matrix_polyhedron A b := by
  rw [mem_rational_matrix_polyhedron, Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ,
    mem_rational_matrix_polyhedron, Pi.le_def]
  simp only [Matrix.mulVec, dotProduct, integral_direction_linear_form,
    Fin.sum_univ_succ (n := n), mat, rhs, Matrix.map_apply, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Rat.coe_castHom, Rat.cast_neg,
    Rat.cast_intCast, Rat.cast_zero, Rat.cast_one, one_mul, neg_mul, Finset.sum_neg_distrib,
    zero_mul, zero_add]
  constructor
  · rintro ⟨hu,hl,hx⟩
    exact ⟨by linarith, hx⟩
  · rintro ⟨rfl,hx⟩
    exact ⟨by linarith, by linarith, hx⟩

theorem image (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ) :
    (fun x : Fin (n + 1) → ℝ ↦ x 0) '' rational_matrix_polyhedron (mat A d) (rhs b) =
      integral_direction_linear_form d '' rational_matrix_polyhedron A b := by
  ext t
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hm := (mem_cons A b d (y 0) (Fin.tail y)).mp (by rwa [Fin.cons_self_tail])
    exact ⟨Fin.tail y, hm.2, hm.1.symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_, (mem_cons A b d _ x).mpr ⟨rfl,hx⟩, Fin.cons_zero _ _⟩

theorem continuous_objective (d : Fin n → ℤ) :
    Continuous (integral_direction_linear_form d) := by
  unfold integral_direction_linear_form dotProduct
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

theorem compact_image (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    IsCompact (integral_direction_linear_form d '' rational_matrix_polyhedron A b) :=
  hc.image (continuous_objective d)

theorem compact_projection (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    IsCompact ((fun x : Fin (n + 1) → ℝ ↦ x 0) ''
      rational_matrix_polyhedron (mat A d) (rhs b)) := by
  rw [image]
  exact compact_image A b d hc

end FlatnessBits.Graph
