/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_3_1

noncomputable section

open scoped BigOperators

section Chapter12Theorem1233ActiveProjection

variable {n m : ℕ}

namespace StandardPenaltyProblem

/-- The Chapter 12 active-constraint value vector `ĉ(x)` with entries `c_i(x)` on
`E ∪ I(xStar)` and `0` on inactive constraints. -/
def activeConstraintValues
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  let _ :
      DecidablePred (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar) :=
    Classical.decPred _
  ∑ i : Fin m,
    EuclideanSpace.single i
      (if i ∈ problem.activeConstraintSet xStar then problem.constraint i x else 0)

/-- On the active set `E ∪ I(xStar)`, `problem.activeConstraintValues x xStar`
recovers the constraint values `c_i(x)`. -/
theorem activeConstraintValues_of_mem_activeConstraintSet
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) {i : Fin m}
    (hi : i ∈ problem.activeConstraintSet xStar) :
    problem.activeConstraintValues x xStar i = problem.constraint i x := by
  classical
  -- Evaluate the active-value sum at an active coordinate and collapse the `single/proj` basis.
  simp [StandardPenaltyProblem.activeConstraintValues, hi]

/-- Outside `E ∪ I(xStar)`, `problem.activeConstraintValues x xStar` vanishes. -/
theorem activeConstraintValues_of_not_mem_activeConstraintSet
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) {i : Fin m}
    (hi : i ∉ problem.activeConstraintSet xStar) :
    problem.activeConstraintValues x xStar i = 0 := by
  classical
  -- Inactive coordinates contribute only zeros in the source active-value vector.
  simp [StandardPenaltyProblem.activeConstraintValues, hi]

/-- The canonical active Jacobian `A(x)` whose `i`-th active column is
`gradient (problem.constraint i) x` and whose inactive columns are `0`. -/
def activeConstraintJacobian
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let _ :
      DecidablePred (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar) :=
    Classical.decPred _
  ∑ i : Fin m,
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).smulRight
      (if i ∈ problem.activeConstraintSet xStar then
        @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x
      else
        0))

/-- On active indices, the adjoint of `problem.activeConstraintJacobian x xStar` evaluates by the
constraint gradient `gradient (problem.constraint i) x`. -/
theorem activeConstraintJacobian_adjoint_apply_of_mem_activeConstraintSet
    (problem : StandardPenaltyProblem n m)
    (x xStar p : EuclideanSpace ℝ (Fin n)) {i : Fin m}
    (hi : i ∈ problem.activeConstraintSet xStar) :
    ((problem.activeConstraintJacobian x xStar).adjoint p) i =
      dotProduct p
        (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) := by
  classical
  have hcolumn :
      problem.activeConstraintJacobian x xStar (EuclideanSpace.single i (1 : ℝ)) =
        @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x := by
    -- Evaluate the Jacobian on the `i`-th basis vector to isolate the active column.
    ext j
    simp [StandardPenaltyProblem.activeConstraintJacobian, ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro c _ hci
      simp [hci]
    · intro hi_univ
      simp at hi_univ
  have hfderiv :
      (fderiv ℝ (problem.constraint i) x) p =
        dotProduct p
          (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) := by
    -- Rewrite the Fréchet derivative through `toDual`, then convert the real inner product to a
    -- Euclidean dot product.
    have hfrechet :
        fderiv ℝ (problem.constraint i) x =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply
        (fderiv ℝ (problem.constraint i) x)).symm
    calc
      (fderiv ℝ (problem.constraint i) x) p =
          inner ℝ
            (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) p := by
              exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T p) hfrechet
      _ =
          inner ℝ p
            (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) := by
              rw [real_inner_comm]
      _ =
          dotProduct p
            (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              simp [dotProduct_comm]
  -- Test the adjoint against the `i`-th basis vector and rewrite through the computed column.
  calc
    ((problem.activeConstraintJacobian x xStar).adjoint p) i =
        (fderiv ℝ (problem.constraint i) x) p := by
          simpa [EuclideanSpace.inner_single_right, one_smul, hcolumn] using
            (problem.activeConstraintJacobian x xStar).adjoint_inner_left
              (EuclideanSpace.single i (1 : ℝ)) p
    _ =
        dotProduct p
          (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) := hfderiv

/-- On inactive indices, the adjoint of `problem.activeConstraintJacobian x xStar` vanishes. -/
theorem activeConstraintJacobian_adjoint_apply_of_not_mem_activeConstraintSet
    (problem : StandardPenaltyProblem n m)
    (x xStar p : EuclideanSpace ℝ (Fin n)) {i : Fin m}
    (hi : i ∉ problem.activeConstraintSet xStar) :
    ((problem.activeConstraintJacobian x xStar).adjoint p) i = 0 := by
  classical
  have hcolumn :
      problem.activeConstraintJacobian x xStar (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    -- Evaluate the Jacobian on the inactive basis vector: every summand vanishes.
    ext j
    simp [StandardPenaltyProblem.activeConstraintJacobian, ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro c _ hci
      simp [hci]
    · intro hi_univ
      simp at hi_univ
  -- The computed zero column forces the adjoint coordinate at `i` to vanish.
  simpa [EuclideanSpace.inner_single_right, one_smul, hcolumn] using
    (problem.activeConstraintJacobian x xStar).adjoint_inner_left
      (EuclideanSpace.single i (1 : ℝ)) p

/-- The canonical Chapter 12 projection `P_k`, viewed as the orthogonal projection onto
`ker ((problem.activeConstraintJacobian x xStar)ᵀ)`. -/
def activeConstraintNullspaceProjection
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((problem.activeConstraintJacobian x xStar).adjoint.toLinearMap.ker).starProjection

/-- Rewriting `problem.activeConstraintNullspaceProjection x xStar` exposes the ambient
orthogonal projection onto `ker ((problem.activeConstraintJacobian x xStar)ᵀ)`. -/
theorem activeConstraintNullspaceProjection_eq_starProjection
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    problem.activeConstraintNullspaceProjection x xStar =
      ((problem.activeConstraintJacobian x xStar).adjoint.toLinearMap.ker).starProjection := by
  -- This owner-level bridge lets later proofs rewrite to the canonical submodule projection
  -- without unfolding the Chapter 12 owner in place.
  rfl

/-- `problem.activeConstraintNullspaceProjection x xStar` lands in the nullspace of
`(problem.activeConstraintJacobian x xStar)ᵀ`. -/
theorem activeConstraintNullspaceProjection_mapsToKer
    (problem : StandardPenaltyProblem n m)
    (x xStar p : EuclideanSpace ℝ (Fin n)) :
    (problem.activeConstraintJacobian x xStar).adjoint
        (problem.activeConstraintNullspaceProjection x xStar p) = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (problem.activeConstraintJacobian x xStar).adjoint.toLinearMap.ker
  -- The orthogonal projection lands in the kernel by construction.
  have hmem : problem.activeConstraintNullspaceProjection x xStar p ∈ K := by
    simpa [StandardPenaltyProblem.activeConstraintNullspaceProjection, K] using
      Submodule.starProjection_apply_mem K p
  exact LinearMap.mem_ker.mp hmem

/-- `problem.activeConstraintNullspaceProjection x xStar` fixes vectors already in
`ker ((problem.activeConstraintJacobian x xStar)ᵀ)`. -/
theorem activeConstraintNullspaceProjection_fixesKer
    (problem : StandardPenaltyProblem n m)
    (x xStar p : EuclideanSpace ℝ (Fin n))
    (hp : (problem.activeConstraintJacobian x xStar).adjoint p = 0) :
    problem.activeConstraintNullspaceProjection x xStar p = p := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (problem.activeConstraintJacobian x xStar).adjoint.toLinearMap.ker
  have hp_mem : p ∈ K := by
    simpa [K, LinearMap.mem_ker] using hp
  -- Vectors already in the kernel are fixed by the orthogonal projection onto that kernel.
  simpa [StandardPenaltyProblem.activeConstraintNullspaceProjection, K] using
    (Submodule.starProjection_eq_self_iff (K := K)).2 hp_mem

end StandardPenaltyProblem

/-- The projected model-error ratio from `(12.3.12)`,
`‖P_k ((B_k - W(x*, λ*)) (d_k))‖ / ‖d_k‖`. -/
def sqpProjectedHessianErrorRatio
    (P : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (WStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → ℝ :=
  fun k ↦ ‖P k ((B k - WStar) (d k))‖ / ‖d k‖

/-- Unfolding `sqpProjectedHessianErrorRatio P B WStar d k` gives the displayed quotient from
`(12.3.12)`. -/
theorem sqpProjectedHessianErrorRatio_apply
    (P : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (WStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    sqpProjectedHessianErrorRatio P B WStar d k =
      ‖P k ((B k - WStar) (d k))‖ / ‖d k‖ :=
  rfl

/-- Helper for Chapter12 Theorem 12.3.3: the projected Hessian-model error ratio is
pointwise nonnegative because it is a norm quotient. -/
theorem sqpProjectedHessianErrorRatio_nonneg
    (P : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (WStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 ≤ sqpProjectedHessianErrorRatio P B WStar d k := by
  -- Normalize to the displayed quotient from `(12.3.12)` and use norm nonnegativity.
  rw [sqpProjectedHessianErrorRatio_apply]
  positivity

end Chapter12Theorem1233ActiveProjection
