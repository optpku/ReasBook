/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9

/-!
Conforti, Cornuéjols and Zambelli, §9.1.2, pp. 359–361.
The book parametrizes an ellipsoid by the matrix acting on the displacement.
The affine image parametrization in Remark 9.9 uses the inverse matrix.
The certificate transport below takes the two inclusions as input. It makes
no assertion about computing a rounding or the number of bit operations.
-/

open scoped Matrix
open FlatnessSupport

namespace FlatnessGeometry

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {a : Fin n → ℚ}
  {P : Set (Fin n → ℝ)}

/-- The book's E(C,a) = {x | ‖C(x − a)‖₂ ≤ 1}. -/
noncomputable def E (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) : Set (Fin n → ℝ) :=
  euclideanEllipsoid (C.map (Rat.castHom ℝ)) (fun i ↦ (a i : ℝ))

theorem mem_E {x : Fin n → ℝ} :
    x ∈ E C a ↔
      euclideanNorm (C.map (Rat.castHom ℝ) *ᵥ (x - fun i ↦ (a i : ℝ))) ≤ 1 :=
  Iff.rfl

/-- Inversion may be performed over the input field before embedding into ℝ. -/
theorem image_eq_E_inv (hC : IsUnit C.det) :
    rational_ellipsoid C a = E C⁻¹ a := by
  have hinv : (C.map (Rat.castHom ℝ))⁻¹ = (C⁻¹).map (Rat.castHom ℝ) := by
    apply Matrix.inv_eq_right_inv
    let f : Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) ℝ :=
      (Rat.castHom ℝ).mapMatrix
    change f C * f (C⁻¹) = 1
    rw [← map_mul, Matrix.mul_nonsing_inv C hC, map_one]
  rw [rationalEllipsoid_eq_supportEuclideanEllipsoid hC, hinv, E]

theorem E_eq_image_inv (hC : IsUnit C.det) :
    E C a = rational_ellipsoid C⁻¹ a := by
  rw [image_eq_E_inv (Matrix.isUnit_nonsing_inv_det C hC),
    Matrix.nonsing_inv_nonsing_inv C hC]

theorem compact_E (hC : IsUnit C.det) : IsCompact (E C a) := by
  rw [E_eq_image_inv hC]
  exact isCompact_directAffineEuclideanBall _ _

/-- Geometric alternative of Remark 9.9 in the book's coordinates. -/
theorem exists_E_certificate (hC : IsUnit C.det) :
    Nonempty (Sum (IntegralPointCertificate (E C a))
      (EllipsoidFlatDirectionCertificate (E C a))) := by
  rw [E_eq_image_inv hC]
  exact existsCertifiedOutput_of_nonsingularRationalEllipsoid a C⁻¹
    (Matrix.isUnit_nonsing_inv_det C hC)

/-- Multiplying the constraint matrix by n+1 contracts the ellipsoid. -/
def innerMatrix (C : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  ((n : ℚ) + 1) • C

theorem innerMatrix_nonsingular (hC : IsUnit C.det) : IsUnit (innerMatrix C).det := by
  rw [innerMatrix, Matrix.det_smul]
  exact (isUnit_iff_ne_zero.mpr (by positivity)).mul hC

private theorem map_innerMatrix :
    (innerMatrix C).map (Rat.castHom ℝ) = ((n : ℝ) + 1) • C.map (Rat.castHom ℝ) := by
  ext i j
  simp [innerMatrix, Matrix.smul_apply, smul_eq_mul]

/-- The outer ellipsoid is the dilation of the inner ellipsoid about a.
This identity also holds when n = 0. -/
theorem outer_eq_dilation :
    E C a = (fun x : Fin n → ℝ ↦ (fun i ↦ (a i : ℝ)) + ((n : ℝ) + 1) •
      (x - fun i ↦ (a i : ℝ))) '' E (innerMatrix C) a := by
  let c : Fin n → ℝ := fun i ↦ (a i : ℝ)
  let t : ℝ := (n : ℝ) + 1
  have ht : t ≠ 0 := by
    unfold t
    positivity
  have hmem (y : Fin n → ℝ) :
      c + t • (y - c) ∈ E C a ↔ y ∈ E (innerMatrix C) a := by
    rw [mem_E, mem_E, map_innerMatrix]
    change euclideanNorm (C.map (Rat.castHom ℝ) *ᵥ (c + t • (y - c) - c)) ≤ 1 ↔
      euclideanNorm ((t • C.map (Rat.castHom ℝ)) *ᵥ (y - c)) ≤ 1
    rw [add_sub_cancel_left, Matrix.mulVec_smul, Matrix.smul_mulVec]
  ext x
  constructor
  · intro hx
    let y := c + t⁻¹ • (x - c)
    have hy : c + t • (y - c) = x := by
      unfold y
      rw [add_sub_cancel_left, smul_inv_smul₀ ht]
      abel
    exact ⟨y, (hmem y).mp (hy.symm ▸ hx), hy⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hmem y).mpr hy

theorem outer_width (hC : IsUnit C.det) (d : Fin n → ℤ) :
    directional_width (E C a) d =
      ((n : ℝ) + 1) * directional_width (E (innerMatrix C) a) d := by
  have hne : (E (innerMatrix C) a).Nonempty :=
    ⟨_, center_mem_euclideanEllipsoid _ _⟩
  rw [outer_eq_dilation]
  exact directionalWidth_image_centerDilate hne (compact_E (innerMatrix_nonsingular hC))
    (by positivity) d

theorem width_le_of_sandwich (hC : IsUnit C.det)
    (hin : E (innerMatrix C) a ⊆ P) (hout : P ⊆ E C a) (d : Fin n → ℤ) :
    directional_width P d ≤
      ((n : ℝ) + 1) * directional_width (E (innerMatrix C) a) d := by
  have hne : P.Nonempty := ⟨_, hin (center_mem_euclideanEllipsoid _ _)⟩
  exact (directionalWidth_mono hne (compact_E hC) hout).trans_eq (outer_width hC d)

/-- The sharp bound in Remark 9.9 scales to the bound in Theorem 9.10. -/
theorem scaled_bound (n : ℕ) :
    ((n : ℝ) + 1) * ellipsoid_flatness_bound n = flat_direction_bound n := by
  rw [← flatDirectionBound_eq_mul_ellipsoidFlatnessBound]
  cases n <;> simp [ellipsoid_flatness_bound, ellipsoidFlatnessBound]

/-- Transport the actual point or nonzero direction, preserving its integer coordinates.
The set P may in particular be the rational polytope {x | Ax ≤ b}. -/
def liftCertificate (hC : IsUnit C.det)
    (hin : E (innerMatrix C) a ⊆ P) (hout : P ⊆ E C a) :
    Sum (IntegralPointCertificate (E (innerMatrix C) a))
      (EllipsoidFlatDirectionCertificate (E (innerMatrix C) a)) →
    Sum (IntegralPointCertificate P) (FlatDirectionCertificate P)
  | .inl z => .inl ⟨z.1, hin z.2⟩
  | .inr d => .inr ⟨d.1.1, d.1.2.1, by
      calc
        directional_width P d.1.1 ≤
            ((n : ℝ) + 1) * directional_width (E (innerMatrix C) a) d.1.1 :=
          width_le_of_sandwich hC hin hout _
        _ ≤ ((n : ℝ) + 1) * ellipsoid_flatness_bound n :=
          mul_le_mul_of_nonneg_left d.2 (by positivity)
        _ = flat_direction_bound n := scaled_bound n⟩

/-- Erasing the proofs exposes exactly the original branch and vector. -/
theorem liftCertificate_preserves_data (hC : IsUnit C.det)
    (hin : E (innerMatrix C) a ⊆ P) (hout : P ⊆ E C a)
    (cert : Sum (IntegralPointCertificate (E (innerMatrix C) a))
      (EllipsoidFlatDirectionCertificate (E (innerMatrix C) a))) :
    (liftCertificate hC hin hout cert).map (fun z ↦ z.1) (fun d ↦ d.1) =
      cert.map (fun z ↦ z.1) (fun d ↦ d.1.1) := by
  cases cert <;> rfl

/-- Adapter for the affine-image output type of Remark 9.9. The inverse
appears only in the input specification. Neither branch recomputes it. -/
def liftImageCertificate (hC : IsUnit C.det)
    (hin : E (innerMatrix C) a ⊆ P) (hout : P ⊆ E C a)
    (cert : Sum (IntegralPointCertificate (rational_ellipsoid (innerMatrix C)⁻¹ a))
      (EllipsoidFlatDirectionCertificate (rational_ellipsoid (innerMatrix C)⁻¹ a))) :
    Sum (IntegralPointCertificate P) (FlatDirectionCertificate P) := by
  apply liftCertificate hC hin hout
  rw [E_eq_image_inv (innerMatrix_nonsingular hC)]
  exact cert

theorem exists_polytope_certificate_of_sandwich {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (hC : IsUnit C.det)
    (hin : E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b)
    (hout : rational_matrix_polyhedron A b ⊆ E C a) :
    Nonempty (Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
      (FlatDirectionCertificate (rational_matrix_polyhedron A b))) :=
  (exists_E_certificate (a := a) (innerMatrix_nonsingular hC)).map
    (liftCertificate hC hin hout)

#print axioms image_eq_E_inv
#print axioms E_eq_image_inv
#print axioms outer_eq_dilation
#print axioms outer_width
#print axioms width_le_of_sandwich
#print axioms scaled_bound
#print axioms liftCertificate
#print axioms liftCertificate_preserves_data
#print axioms liftImageCertificate
#print axioms exists_polytope_certificate_of_sandwich

end FlatnessGeometry
