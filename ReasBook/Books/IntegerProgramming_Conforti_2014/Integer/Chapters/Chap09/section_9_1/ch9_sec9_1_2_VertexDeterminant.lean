/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexQuotient

namespace FlatnessBits.VertexDeterminant
open Binary BitRoutine VertexQuotient
attribute [local irreducible] GaugeProduct.product GaugeProduct.sum divide
variable {n : ℕ} {s : Bits}

abbrev Table (n : ℕ) := Matrix (Fin n) (Fin n) BitRoutine

def Reads (D : Table n) (s : Bits) (M : Matrix (Fin n) (Fin n) ℚ) :=
  ∀ i j, (D i j).Emits s (rational (M i j))

def code : {n : ℕ} → Table n → BitRoutine
  | 0, _ => literal 1
  | n + 1, D => GaugeProduct.sum (fun j : Fin (n + 1) =>
    GaugeProduct.product (GaugeProduct.product (literal ((-1 : ℚ)^j.val)) (D 0 j))
      (code (D.submatrix Fin.succ j.succAbove)))

theorem determinant (D : Table n) (M : Matrix (Fin n) (Fin n) ℚ) (h : Reads D s M) :
    (code D).Emits s (rational M.det) := by
  induction n with
  | zero =>
    rw [code,Matrix.det_isEmpty]
    exact constantQ _ _
  | succ n ih =>
    rw [code,Matrix.det_succ_row_zero]
    apply GaugeProduct.summed
    intro j
    exact GaugeProduct.times (GaugeProduct.times (constantQ _ _) (h 0 j))
      (ih _ _ (fun i k => h i.succ (j.succAbove k)))

def coordinate (D : Table n) (v : Fin n → BitRoutine) (j : Fin n) :=
  divide (code (D.updateCol j v)) (code D)

theorem solved (D : Table n) (M : Matrix (Fin n) (Fin n) ℚ) (h : Reads D s M)
    (v : Fin n → BitRoutine) (b : Fin n → ℚ) (hv : ∀ i, (v i).Emits s (rational (b i)))
    (hu : IsUnit M.det) (j : Fin n) :
    (coordinate D v j).Emits s (rational ((Matrix.mulVec (Checked.shapeInverse M) b) j)) := by
  have he : Reads (D.updateCol j v) s (M.updateCol j b) := by
    intro i k
    by_cases e : k = j
    · subst k
      rw [Matrix.updateCol_self,Matrix.updateCol_self]
      exact hv i
    · rw [Matrix.updateCol_ne e,Matrix.updateCol_ne e]
      exact h i k
  rw [(eq_div_iff hu.ne_zero).mpr (CramerIdentity.entry M b j hu)]
  exact divided (determinant _ _ he) (determinant D M h) hu.ne_zero

end FlatnessBits.VertexDeterminant
