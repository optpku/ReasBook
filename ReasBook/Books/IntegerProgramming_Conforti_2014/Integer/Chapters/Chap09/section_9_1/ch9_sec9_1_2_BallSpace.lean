/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallBoxInterior

/-! A full coordinate space for cuts. The upper triangle is ignored
by both the query and the normal, without constraining the search space. -/
namespace FlatnessBits.BallSpace
open Columns FlatnessSupport BallGain Precision BallBox BallCut
open scoped Matrix
variable {m n : ℕ}

abbrev Index (n : ℕ) := Fin n × Option (Fin n)
abbrev Space (n : ℕ) (K : Type) := Index n → K

def pack {K : Type} (X : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Space n K
  | (i,none) => x i
  | (i,some j) => X i j

def mat {K : Type} [Zero K] (z : Space n K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i < j then 0 else z (i,some j)

def vec {K : Type} (z : Space n K) := fun i => z (i,none)

theorem triangular {K : Type} [Zero K] (z : Space n K) : Lower (mat z) := by
  intro i j h
  simp [mat,h]

def coeff (p : Plane n) := pack (mat (pack p.1 p.2.1)) p.2.1

theorem evaluate (p : Plane n) (z : Space n ℝ) :
    (fun i => (coeff p i : ℝ)) ⬝ᵥ z = score p (mat z) (vec z) := by
  unfold score dotProduct
  rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_option,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [coeff,pack,mat,h]

theorem unpack (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : Lower X) (z : Space n ℝ) :
    mat (pack X x + z) = X + mat z ∧ vec (pack X x + z) = x + vec z := by
  refine ⟨?_,rfl⟩
  ext i j
  by_cases h : i < j
  · simp [mat,h,hx i j h]
  · simp [mat,pack,h]

theorem spread (U : Space n ℝ) {r : ℝ} (hr : 0 ≤ r) (hu : ∀ i, |U i| ≤ r) :
    (∀ i j, |mat U i j| ≤ r) ∧ (∀ i, |vec U i| ≤ r) := by
  refine ⟨?_,fun i => hu (i,none)⟩
  intro i j
  by_cases h : i < j
  · simpa [mat,h] using hr
  · simpa [mat,h] using hu (i,some j)

end FlatnessBits.BallSpace
