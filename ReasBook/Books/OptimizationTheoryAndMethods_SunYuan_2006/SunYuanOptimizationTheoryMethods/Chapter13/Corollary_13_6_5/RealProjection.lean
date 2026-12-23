/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import SunYuanOptimizationTheoryMethods.Chapter01.Exercise_1_5

noncomputable section
open scoped Matrix Matrix.Norms.L2Operator

namespace SunYuanProjection

variable {m n : ℕ}

/-- matrix multiplication under
`Matrix.toEuclideanLin` agrees with composition of the two matrix actions. -/
theorem toEuclideanLin_mul_apply
    {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  -- Compare both matrix actions coordinatewise.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- changing the `DecidableEq` witness does not alter a
Euclidean basis vector. -/
private lemma euclideanSingle_eq_of_decidableEq
    {ι : Type} (d₁ d₂ : DecidableEq ι) (j : ι) (c : ℝ) :
    @EuclideanSpace.single ι ℝ _ d₁ j c = @EuclideanSpace.single ι ℝ _ d₂ j c := by
  -- Compare the two point-mass vectors coordinatewise.
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- each coordinate of `A⁺` matches the chosen
kernel-complement preimage formula for the real pseudoinverse. -/
private lemma realPseudoinverseEntry_eq_projectedPreimageCoord
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    (A⁺) i j =
      ((((LinearMap.kerComplementEquivRange A.toEuclideanLin
          (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (A.toEuclideanLin.range.orthogonalProjectionOnto
            (EuclideanSpace.single j (1 : ℝ))) : (A.toEuclideanLin).kerᗮ) :
          EuclideanSpace ℝ (Fin m)) i) := by
  -- Unfold the pseudoinverse definition once and normalize the basis-vector spelling.
  classical
  simp only [Matrix.pseudoinverse]
  rw [euclideanSingle_eq_of_decidableEq _ _ j (1 : ℝ)]
  rfl

/-- `Matrix.pseudoinverseMulVec A b` is the chosen
least-norm preimage of the orthogonal projection of `b` onto `range(A)`. -/
private lemma realPseudoinverseMulVec_eq_projectedPreimage
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Matrix.pseudoinverseMulVec A b =
      ((((LinearMap.kerComplementEquivRange A.toEuclideanLin
          (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (A.toEuclideanLin.range.orthogonalProjectionOnto b) :
          (A.toEuclideanLin).kerᗮ) : EuclideanSpace ℝ (Fin m))) := by
  let F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (A⁺).toEuclideanLin
  let G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((A.toEuclideanLin).kerᗮ).subtype ∘ₗ
      ((LinearMap.kerComplementEquivRange A.toEuclideanLin
        (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm.toLinearMap ∘ₗ
        A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap)
  have hsingle :
      ∀ j : Fin n, F (EuclideanSpace.single j (1 : ℝ)) = G (EuclideanSpace.single j (1 : ℝ)) := by
    intro j
    ext i
    -- Compare both linear maps on the Euclidean basis vectors.
    calc
      F (EuclideanSpace.single j (1 : ℝ)) i = (A⁺) i j := by
        simp [F, Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single,
          PiLp.toLp_apply]
      _ =
          ((((LinearMap.kerComplementEquivRange A.toEuclideanLin
              (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
              (A.toEuclideanLin.range.orthogonalProjectionOnto
                (EuclideanSpace.single j (1 : ℝ))) : (A.toEuclideanLin).kerᗮ) :
              EuclideanSpace ℝ (Fin m)) i) :=
        realPseudoinverseEntry_eq_projectedPreimageCoord A i j
      _ = G (EuclideanSpace.single j (1 : ℝ)) i := by
        simp [G]
  have hsum :
      ∀ x : EuclideanSpace ℝ (Fin n),
        x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
    intro x
    ext k
    symm
    simpa [Pi.single_apply] using congrArg (fun v : Fin n → ℝ => v k)
      (Pi.sum_single_apply (v := fun j : Fin n => x.ofLp j))
  -- Since both sides are linear and agree on the standard basis, they agree everywhere.
  calc
    Matrix.pseudoinverseMulVec A b = F b := rfl
    _ = G b := by
      rw [hsum b]
      simp [F, G, hsingle, map_sum]
    _ =
        ((((LinearMap.kerComplementEquivRange A.toEuclideanLin
            (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (A.toEuclideanLin.range.orthogonalProjectionOnto b) :
            (A.toEuclideanLin).kerᗮ) : EuclideanSpace ℝ (Fin m))) := by
      simp [G]

/-- applying `A.toEuclideanLin` to
`Matrix.pseudoinverseMulVec A b` returns the orthogonal projection of `b` onto `range(A)`. -/
lemma realToEuclideanLin_pseudoinverseMulVec
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (Matrix.pseudoinverseMulVec A b) =
      A.toEuclideanLin.range.orthogonalProjectionOnto b := by
  -- Rewrite to the chosen kernel-complement preimage and apply the range equivalence.
  rw [realPseudoinverseMulVec_eq_projectedPreimage]
  exact congrArg Subtype.val
    ((LinearMap.kerComplementEquivRange A.toEuclideanLin
      (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).apply_symm_apply
      (A.toEuclideanLin.range.orthogonalProjectionOnto b))

/-- vectors orthogonal to `range(A)` are annihilated by
`Aᵀ`. -/
lemma orthogonalComplement_eq_zero_under_transpose
    (A : Matrix (Fin n) (Fin m) ℝ) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ A.toEuclideanLin.rangeᗮ) :
    Matrix.toEuclideanLin A.transpose v = 0 := by
  -- Convert orthogonality into membership in the adjoint kernel.
  rw [LinearMap.orthogonal_range] at hv
  have hker : LinearMap.adjoint (Matrix.toEuclideanLin A) v = 0 := by
    simpa [LinearMap.mem_ker] using hv
  have hAdj : Matrix.toEuclideanLin A.transpose = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A))
  simpa [hAdj] using hker

end SunYuanProjection
