/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisInnerCost

/-! Moment estimates for the outer inclusion in 9.7(2). All tests are
polynomial expressions and absolute values, including at rows with zero slack. -/
namespace FlatnessBits.Moment
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ}

section Algebra
variable {K : Type} [CommRing K] (U : Matrix (Fin m) (Fin n) K) (s w : Fin m → K)

def mass := ∑ i, w i * s i ^ 2
def first (j : Fin n) := ∑ i, w i * s i * U i j
def second (j k : Fin n) := ∑ i, w i * U i j * U i k

theorem linear (y : Fin n → K) :
    ∑ j, first U s w j * y j = ∑ i, w i * s i * (U i ⬝ᵥ y) := by
  simp only [first,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem quadratic (y : Fin n → K) :
    ∑ j, ∑ k, second U w j k * y j * y k = ∑ i, w i * (U i ⬝ᵥ y) ^ 2 := by
  simp only [second,Finset.sum_mul]
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dotProduct,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
end Algebra

def residue {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (U : Matrix (Fin m) (Fin n) K) (s w : Fin m → K) :=
  (∑ j, |first U s w j|) +
    ∑ j, ∑ k, |(1 : Matrix (Fin n) (Fin n) K) j k - second U w j k|

variable (U : Matrix (Fin m) (Fin n) ℝ) (s w : Fin m → ℝ) (y : Fin n → ℝ)

theorem deviation :
    (∑ j, ∑ k, ((1 : Matrix (Fin n) (Fin n) ℝ) j k - second U w j k) * y j * y k)
      = euclideanNorm y ^ 2 - ∑ i, w i * (U i ⬝ᵥ y) ^ 2 := by
  simp only [sub_mul,Finset.sum_sub_distrib,quadratic,← dotProduct_self_eq_euclideanNorm_sq]
  simp [Matrix.one_apply,dotProduct]

theorem bound_error {t : ℝ} (ht : 1 ≤ t) (hy : ∀ j, |y j| ≤ t) :
    (euclideanNorm y ^ 2 - ∑ i, w i * (U i ⬝ᵥ y) ^ 2) +
    (1 - t) * (∑ i, w i * s i * (U i ⬝ᵥ y)) ≤ residue U s w * t ^ 2 := by
  rw [← deviation,← linear,add_comm,residue,add_mul,Finset.sum_mul,Finset.sum_mul,
    Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr ht)]
    calc
      _ ≤ t * (|first U s w j| * t) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _))
          (by positivity) (by linarith)
      _ = _ := by ring
  · apply Finset.sum_le_sum
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hy j) (hy k) (abs_nonneg _) (by linarith))
      (abs_nonneg _)

end FlatnessBits.Moment
