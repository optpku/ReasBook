/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_64.PenalizedQuadraticRelaxation

/-!
Penalized quadratic relaxation of a `0`--`1` linear program.

This item is formalized by the reusable owner namespace `PenalizedQuadraticRelaxation`, with a
source-facing feasible-set, penalty, objective-value, and attained-value API together with thin
bridges to `ZeroOneLinearProgram` and the Chapter 1 LP relaxation.
-/

/- Definition 2.64: let `c ∈ ℤ^n`, `A ∈ ℤ^(m × n)`, `b ∈ ℤ^m`, and `M ∈ ℝ`. The penalized
quadratic relaxation with objective `max c x - M * (x ⬝ᵥ (fun j ↦ 1 - x j))`, constraints
`A x ≤ b`, and box constraints `0 ≤ x ≤ 1` is formalized by the declarations below. -/
#check PenalizedQuadraticRelaxation.feasibleSet
#check PenalizedQuadraticRelaxation.mem_feasibleSet_iff
#check PenalizedQuadraticRelaxation.mem_feasibleSet_iff_mem_toMixedIntegerLinearProgram_lpRelaxation
#check PenalizedQuadraticRelaxation.zeroOneFeasibleSet_subset_feasibleSet
#check PenalizedQuadraticRelaxation.penalty
#check PenalizedQuadraticRelaxation.penalty_def
#check PenalizedQuadraticRelaxation.penalty_eq_zero_of_binary
#check PenalizedQuadraticRelaxation.objectiveValue
#check PenalizedQuadraticRelaxation.objectiveValue_def
#check PenalizedQuadraticRelaxation.objectiveValue_eq_zeroOneLinearProgram_objectiveValue_of_binary
#check PenalizedQuadraticRelaxation.objectiveValues
#check PenalizedQuadraticRelaxation.mem_objectiveValues_iff

namespace PenalizedQuadraticRelaxation

variable {m n : ℕ}

def mass (a : Fin n → ℤ) := ∑ j, |a j|
def scale (A : Matrix (Fin m) (Fin n) ℤ) := 1 + ∑ i, mass (A i)
def coefficient (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :=
  2 * scale A * (1 + mass c)

private theorem mass_nonneg (a : Fin n → ℤ) : 0 ≤ mass a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Magnitude bound in the matrix dimensions and maximum input magnitude.
Only absolute values, finite sums and two multiplications are required. -/
theorem coefficient_bound (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)
    (H : ℤ) (ha : ∀ i j, |A i j| ≤ H) (hc : ∀ j, |c j| ≤ H) :
    coefficient A c ≤ 2 * (1 + m * ((n : ℤ) * H)) * (1 + n * H) := by
  have bound (a : Fin n → ℤ) (h : ∀ j, |a j| ≤ H) : mass a ≤ n * H := by
    simpa [mass] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  have h : ∑ i, mass (A i) ≤ m * ((n : ℤ) * H) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound (A i) (ha i))
  have hpos : 0 ≤ ∑ i, mass (A i) := Finset.sum_nonneg fun _ _ => mass_nonneg _
  unfold coefficient scale
  exact mul_le_mul (by linarith) (by linarith [bound c hc]) (by linarith [mass_nonneg c])
    (by linarith)

private theorem gap (a : Fin n → ℤ) (x y : Fin n → ℝ) (r : ℝ)
    (h : ∀ j, |x j - y j| ≤ r) :
    (∑ j, (a j : ℝ) * x j) - (∑ j, (a j : ℝ) * y j) ≤ (mass a : ℝ) * r := by
  rw [← Finset.sum_sub_distrib,mass,Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub,Int.cast_abs]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))

/-- The penalty dominates the possible gain at every fractional maximizer.
An integer row cannot be violated by less than one after rounding. -/
theorem exercise_2_33 (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ)
    (hne : (ZeroOneLinearProgram.feasibleSet c A b).Nonempty) {x : Fin n → ℝ}
    (hx : x ∈ feasibleSet A b)
    (opt : ∀ y ∈ feasibleSet A b, objectiveValue c (coefficient A c) y ≤
      objectiveValue c (coefficient A c) x) :
    x ∈ ZeroOneLinearProgram.feasibleSet c A b ∧
    ∀ y ∈ ZeroOneLinearProgram.feasibleSet c A b,
      ZeroOneLinearProgram.objectiveValue c y ≤ ZeroOneLinearProgram.objectiveValue c x := by
  obtain ⟨rows,box⟩ := mem_feasibleSet_iff.mp hx
  let D := ∑ j, x j * (1 - x j)
  have term (j) : 0 ≤ x j * (1 - x j) := mul_nonneg (box j).1 (sub_nonneg.mpr (box j).2)
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => term _
  have ha : (1 : ℝ) ≤ scale A := by
    exact_mod_cast (show (1 : ℤ) ≤ scale A from le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => mass_nonneg _))
  have hc : (0 : ℝ) ≤ mass c := by exact_mod_cast mass_nonneg c
  have comp (y) (hy : y ∈ ZeroOneLinearProgram.feasibleSet c A b) (r : ℝ)
      (dist : ∀ j, |x j - y j| ≤ r) :
      2 * (scale A : ℝ) * (1 + (mass c : ℝ)) * D ≤ (mass c : ℝ) * r := by
    have h := opt y (zeroOneFeasibleSet_subset_feasibleSet c A b hy)
    rw [objectiveValue_eq_zeroOneLinearProgram_objectiveValue_of_binary
      (ZeroOneLinearProgram.mem_feasibleSet_iff.mp hy).2,ZeroOneLinearProgram.objectiveValue_def,
      objectiveValue_def,coefficient] at h
    push_cast at h
    simp only [dotProduct] at h
    unfold D
    linarith [gap c x y r dist]
  obtain ⟨z,hz⟩ := hne
  have small : 2 * (scale A : ℝ) * D < 1 := by
    have h := comp z hz 1 (by
      intro j
      obtain ⟨l,u⟩ := box j
      rcases (ZeroOneLinearProgram.mem_feasibleSet_iff.mp hz).2 j with e|e <;>
        rw [abs_le,e] <;> constructor <;> linarith)
    by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ 1 + (mass c : ℝ) by linarith)]
  let u : Fin n → ℤ := fun j => if x j ≤ 1/2 then 0 else 1
  let y : Fin n → ℝ := fun j => u j
  have bit (j) : y j = 0 ∨ y j = 1 := by
    unfold y u
    split <;> simp
  have close (j) : |x j - y j| ≤ 2 * D := by
    have h : x j * (1 - x j) ≤ D := Finset.single_le_sum (fun k _ => term k) (Finset.mem_univ _)
    obtain ⟨l,r⟩ := box j
    unfold y u
    split <;> push_cast <;> rw [abs_le] <;> constructor <;> nlinarith
  have feasible : y ∈ ZeroOneLinearProgram.feasibleSet c A b := by
    refine ZeroOneLinearProgram.mem_feasibleSet_iff.mpr ⟨?_,bit⟩
    intro i
    have row := rows i
    simp only [Matrix.mulVec, dotProduct,Matrix.map_apply,Int.coe_castRingHom] at row ⊢
    have ai : (mass (A i) : ℝ) ≤ scale A := by
      have h : mass (A i) ≤ ∑ j, mass (A j) :=
        Finset.single_le_sum (fun _ _ => mass_nonneg _) (Finset.mem_univ _)
      exact_mod_cast (show mass (A i) ≤ scale A by unfold scale; omega)
    have h := gap (A i) y x (2 * D) (fun j => by rw [abs_sub_comm]; exact close j)
    have hlt : ∑ j, (A i j : ℝ) * y j < (b i : ℝ) + 1 := by
      linarith [mul_le_mul_of_nonneg_right ai hd]
    unfold y at hlt ⊢
    have hint : ∑ j, A i j * u j < b i + 1 := by exact_mod_cast hlt
    exact_mod_cast (show ∑ j, A i j * u j ≤ b i by omega)
  have zero : D = 0 := by
    have h := comp y feasible (2 * D) close
    have h' := mul_le_mul_of_nonneg_right ha (mul_nonneg (show 0 ≤ 1 + (mass c : ℝ) by linarith) hd)
    linarith
  have eq : x = y := by
    funext j
    have h := close j
    rw [zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
    exact h
  rw [← eq] at feasible
  refine ⟨feasible,?_⟩
  intro w hw
  have h := opt w (zeroOneFeasibleSet_subset_feasibleSet c A b hw)
  rw [objectiveValue_eq_zeroOneLinearProgram_objectiveValue_of_binary
        (ZeroOneLinearProgram.mem_feasibleSet_iff.mp hw).2,
      objectiveValue_eq_zeroOneLinearProgram_objectiveValue_of_binary
        (ZeroOneLinearProgram.mem_feasibleSet_iff.mp feasible).2] at h
  exact h

end PenalizedQuadraticRelaxation
