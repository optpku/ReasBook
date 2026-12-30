/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallCutCone

/-! A halfspace on all entries of the direct matrix and center. -/
namespace FlatnessBits.BallCut
open FlatnessSupport Columns
open scoped Matrix
variable {m n : ℕ}

abbrev Plane (n : ℕ) := Shape n × (Fin n → ℚ) × ℚ

noncomputable def score (p : Plane n) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :=
  (∑ j, ∑ k, (p.1 j k : ℝ) * X j k) + (∑ j, (p.2.1 j : ℝ) * x j)

def normal (v u : Fin n → ℚ) (r z d : ℚ) : Plane n :=
  (Matrix.of fun j k => v j * (2 * r * u k), fun j => z * v j, z * d)

theorem evaluated (v u : Fin n → ℚ) (r z d : ℚ)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    score (normal v u r z d) X x =
      2 * (r : ℝ) * ((fun k => (u k : ℝ)) ⬝ᵥ
        (fun k => (fun j => (v j : ℝ)) ⬝ᵥ (fun j => X j k))) +
      (z : ℝ) * ((fun j => (v j : ℝ)) ⬝ᵥ x) := by
  simp only [score,normal,Matrix.of_apply,Rat.cast_mul,Rat.cast_ofNat,dotProduct,
    Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Shape n) (a : Fin n → ℚ)

def row (i : Fin m) := (A * D) i
def gap (i : Fin m) := (b - A *ᵥ a) i
def factor (i : Fin m) := row A D i ⬝ᵥ row A D i + pivot (gap A b a i) ^ 2
def plane (i : Fin m) := normal (A i) (row A D i)
  (pivot (gap A b a i)) (factor A b D a i) (b i)

theorem formula (i : Fin m) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    let R := A.map (Rat.castHom ℝ)
    let u := fun k => (row A D i k : ℝ)
    let r := (pivot (gap A b a i) : ℝ)
    score (plane A b D a i) X x - ((plane A b D a i).2.2 : ℝ) =
      2 * r * (u ⬝ᵥ (R * X) i) - (u ⬝ᵥ u + r ^ 2) * ((b i : ℝ) - (R *ᵥ x) i) := by
  intro R u r
  have hz : (factor A b D a i : ℝ) = u ⬝ᵥ u + r ^ 2 := by
    simp [factor,u,r,dotProduct]
  unfold plane
  rw [evaluated]
  simp only [normal,Rat.cast_mul,hz]
  change 2 * r * (u ⬝ᵥ (R * X) i) + (u ⬝ᵥ u + r ^ 2) * (R *ᵥ x) i -
    (u ⬝ᵥ u + r ^ 2) * (b i : ℝ) = _
  ring

theorem retained (i : Fin m) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (h : directAffineEuclideanBall X x ⊆ rational_matrix_polyhedron A b) :
    score (plane A b D a i) X x ≤ ((plane A b D a i).2.2 : ℝ) := by
  rw [← sub_nonpos,formula,sub_nonpos]
  exact support _ _ _ _ (Rat.cast_nonneg.mpr (positive _).le) ((feasible_iff A b X x).mp h i)

theorem excluded (i : Fin m) (h : ¬ AxisInner.safe A b D a i) :
    ((plane A b D a i).2.2 : ℝ) <
      score (plane A b D a i) (D.map (Rat.castHom ℝ)) (fun j => (a j : ℝ)) := by
  let u := row A D i
  have hq : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hh := outside (u ⬝ᵥ u) (gap A b a i) hq h
  rw [← sub_pos,formula,sub_pos,← Matrix.map_mul]
  have he : (A.map (Rat.castHom ℝ) *ᵥ (fun j => (a j : ℝ))) i = ((A *ᵥ a) i : ℝ) := by
    simp [Matrix.mulVec,dotProduct]
  rw [he]
  have hr : (((u ⬝ᵥ u + pivot (gap A b a i) ^ 2) * gap A b a i : ℚ) : ℝ) <
      ((2 * pivot (gap A b a i) * (u ⬝ᵥ u) : ℚ) : ℝ) := Rat.cast_lt.mpr hh
  simpa only [u,row,gap,Pi.sub_apply,dotProduct,Matrix.map_apply,Rat.coe_castHom,
    Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_sum,Rat.cast_ofNat] using hr

end FlatnessBits.BallCut
