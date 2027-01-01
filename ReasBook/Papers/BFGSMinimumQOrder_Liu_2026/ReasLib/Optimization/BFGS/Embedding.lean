/-
Copyright (c) 2026 Chenyi Li, Benqi Liu, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/APACHE-2.0.txt.
Authors: Chenyi Li, Benqi Liu, Zaiwen Wen, Yin Liu
Adapted by Yin Liu. See AUTHORSHIP.md for the source notices.
-/

-- The coordinate inclusion is independent of the example construction.
import ReasLib.Optimization.BFGS.Realization
namespace BFGS
/-- The first two coordinate vectors in
an ambient Euclidean space. -/
private noncomputable def planeCoordinateFamily (n : ℕ) (h_n : 2 ≤ n) :
    Fin 2 → EuclideanSpace ℝ (Fin n) := fun i ↦
  EuclideanSpace.basisFun (Fin n) ℝ (Fin.castLE h_n i)

/-- The linear map sending the standard
two-dimensional basis to the first two ambient coordinate vectors. -/
private noncomputable def planeCoordinateLinearMap (n : ℕ) (h_n : 2 ≤ n) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Finsupp.linearCombination ℝ (planeCoordinateFamily n h_n)).comp
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr.toLinearMap

/-- The first two coordinate vectors
form an orthonormal family. -/
private theorem planeCoordinateFamily_orthonormal (n : ℕ) (h_n : 2 ≤ n) :
    Orthonormal ℝ (planeCoordinateFamily n h_n) := by
  -- Restrict the ambient standard orthonormal basis along the coordinate inclusion.
  exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp
    (Fin.castLE h_n) (Fin.castLE_injective h_n)

/-- The two-dimensional coordinate map preserves
the Euclidean norm. -/
private theorem planeCoordinateLinearMap_norm (n : ℕ) (h_n : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planeCoordinateLinearMap n h_n x‖ = ‖x‖ := by
  -- Expand both vectors in the same coefficients and compare their self-inner-products.
  let c : Fin 2 →₀ ℝ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr x
  have hImage : planeCoordinateLinearMap n h_n x =
      Finsupp.linearCombination ℝ (planeCoordinateFamily n h_n) c := by
    rfl
  have hSource : Finsupp.linearCombination ℝ
      (EuclideanSpace.basisFun (Fin 2) ℝ) c = x :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearCombination_repr x
  have hImageInner : inner ℝ (planeCoordinateLinearMap n h_n x)
      (planeCoordinateLinearMap n h_n x) =
        c.sum fun i y ↦ (starRingEnd ℝ) y * c i := by
    rw [hImage]
    exact (planeCoordinateFamily_orthonormal n h_n).inner_finsupp_eq_sum_left c c
  have hSourceInner : inner ℝ x x =
      c.sum fun i y ↦ (starRingEnd ℝ) y * c i := by
    have horth := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
      |>.inner_finsupp_eq_sum_left c c
    rw [hSource] at horth
    exact horth
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hImageInner, hSourceInner]

/-- The canonical isometric embedding
into the first two ambient coordinates. -/
noncomputable def embed (n : ℕ) (h_n : 2 ≤ n) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toLinearMap := planeCoordinateLinearMap n h_n
    norm_map' := planeCoordinateLinearMap_norm n h_n }

end BFGS
