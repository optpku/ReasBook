/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_3_1
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_6_1
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_3_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_6_2
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_8_1.ReducedStep
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_8_1.TwoStep
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section

open Filter Asymptotics

section

variable {n m r : ℕ}

local notation "Point" => LagrangeNewtonPoint n
local notation "Multiplier" => LagrangeNewtonMultiplier m
local notation "Reduced" => LagrangeNewtonPoint r

/-- Helper for Chapter12 Theorem 12.8.1: the Chapter 10 linearized constraint pairing is exactly
the Fréchet derivative of the corresponding equality constraint. -/
lemma standardPenaltyLinearizedConstraintPairing_eq_fderiv_constraint
    (problem : StandardPenaltyProblem n m) (xStar d : Point) (i : Fin m) :
    problem.linearizedConstraintPairing xStar d i =
      fderiv ℝ (problem.constraint i) xStar d := by
  -- Reduce the Chapter 10 pairing to the Chapter 8 Euclidean-constraint derivative bridge.
  have hEuclideanConstraint :
      problem.toConstrainedOptimizationProblem.euclideanConstraint i = problem.constraint i := by
    funext x
    simp [ConstrainedOptimizationProblem.euclideanConstraint, Function.comp,
      StandardPenaltyProblem.toConstrainedOptimizationProblem]
  calc
    problem.linearizedConstraintPairing xStar d i =
        fderiv ℝ (problem.toConstrainedOptimizationProblem.euclideanConstraint i) xStar d := by
          simpa [StandardPenaltyProblem.linearizedConstraintPairing] using
            problem.toConstrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint
              xStar.ofLp d.ofLp i
    _ = fderiv ℝ (problem.constraint i) xStar d := by
          rw [hEuclideanConstraint]

/-- Helper for Chapter12 Theorem 12.8.1: the Jacobian action `A(x) λ` is exactly the
multiplier-weighted constraint-gradient combination. -/
private lemma constraintGradientMatrix_mul_eq_constraintGradientCombination
    (problem : EqualityConstrainedProblem n m)
    (x : Point)
    (lam : Multiplier) :
    Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam =
      problem.constraintGradientCombination x lam := by
  -- Compare both vectors coordinatewise after unfolding the matrix action and the gradient sum.
  ext row
  simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
    EqualityConstrainedProblem.constraintGradientMatrix_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Helper for Chapter12 Theorem 12.8.1: under the global `C¹` regularity inherited from the
source `C²` hypotheses, the equality-constrained Lagrangian gradient is
`∇ f(x) - A(x) λ`. -/
lemma gradient_lagrangian_eq_objective_sub_constraintGradientMatrix
    (problem : EqualityConstrainedProblem n m)
    (x : Point)
    (lam : Multiplier)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    gradient (fun y : Point ↦ problem.lagrangian y lam) x =
      gradient problem.objective x -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
  have hToLp : ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → Point) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  let penalty := problem.toStandardPenaltyProblem
  let constrained := penalty.toConstrainedOptimizationProblem
  have hBridgeData :
      ContDiffAt ℝ 2 constrained.objective x.ofLp ∧
        ∀ i, ContDiffAt ℝ 2 (constrained.constraint i) x.ofLp := by
    constructor
    · -- The bridge objective is the source objective precomposed with the linear `toLp` map.
      change ContDiffAt ℝ 2 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveC2.contDiffAt.comp x.ofLp hToLp
    · intro i
      -- Each transported Chapter 8 constraint is the original equality constraint precomposed
      -- with the same linear `toLp` map.
      change ContDiffAt ℝ 2 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintC2 i).contDiffAt.comp x.ofLp hToLp
  have hObjectiveDiff :
      DifferentiableAt ℝ constrained.objective x.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients :
      constrained.HasConstraintGradientsAt x.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      constrained x.ofLp lam.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      constrained.euclideanObjective = problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m,
        constrained.euclideanConstraint i = problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      constrained.euclideanLagrangian lam.ofLp =
        fun y : Point ↦ problem.lagrangian y lam := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Euclidean Chapter 8 Lagrangian directly through the equality-only bridge.
    rw [ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
    simp [constrained, penalty, StandardPenaltyProblem.toConstrainedOptimizationProblem,
      EqualityConstrainedProblem.toStandardPenaltyProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  -- Rewrite the Euclidean constrained-problem identity into the native Chapter 12 owners.
  simpa [EqualityConstrainedProblem.toStandardPenaltyProblem,
    EqualityConstrainedProblem.lagrangian_eq,
    EqualityConstrainedProblem.constraintGradientCombination_eq,
    constraintGradientMatrix_mul_eq_constraintGradientCombination]
    using hGradientEq

/-- Helper for Chapter12 Theorem 12.8.1: for the equality-only standard-penalty bridge, the
active-constraint orthogonality condition is exactly the vanishing of the adjoint Jacobian
action `A(x*)ᵀ p`. -/
lemma standardPenaltyActiveOrthogonal_iff_constraintGradientAdjoint_eq_zero
    (problem : EqualityConstrainedProblem n m)
    (xStar p : Point)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    problem.toStandardPenaltyProblem.activeConstraintOrthogonal xStar p ↔
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p = 0 := by
  have hAdj :
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar).transpose := by
    -- Rewrite the Jacobian adjoint through the transpose matrix map once and reuse it on each
    -- active-constraint component.
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint
        (problem.constraintGradientMatrix xStar)).symm
  have hActive :
      ∀ i : Fin m, i ∈ problem.toStandardPenaltyProblem.activeConstraintSet xStar := by
    -- In the equality-only bridge every constraint index is active.
    intro i
    rw [StandardPenaltyProblem.mem_activeConstraintSet_iff_eq_or_mem_activeIneqIndexSet]
    exact Or.inl i.2
  have hCoord :
      ∀ i : Fin m,
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p) i =
          problem.toStandardPenaltyProblem.linearizedConstraintPairing xStar p i := by
    intro i
    have hGrad :
        HasGradientAt (problem.constraint i) (gradient (problem.constraint i) xStar) xStar := by
      -- The source `C²` regularity identifies the constraint derivative with its gradient row.
      exact ((hConstraintContDiff i).contDiffAt.differentiableAt (by norm_num)).hasGradientAt
    have hFDeriv :
        fderiv ℝ (problem.constraint i) xStar =
          InnerProductSpace.toDual ℝ Point (gradient (problem.constraint i) xStar) := by
      simpa using hGrad.hasFDerivAt.fderiv
    -- Route correction: rewrite the adjoint coordinate through the transpose matrix and then use
    -- the existing Chapter 10 pairing lemma instead of recursive `simp` on inner products.
    calc
      ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p) i
          = ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar).transpose) p) i := by
              rw [hAdj]
      _ = ((problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp) i := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = dotProduct ((gradient (problem.constraint i) xStar).ofLp) p.ofLp := by
            simp only [EqualityConstrainedProblem.constraintGradientMatrix_apply, Matrix.mulVec,
              dotProduct, Matrix.transpose_apply]
      _ = inner ℝ (gradient (problem.constraint i) xStar) p := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial]
            rw [dotProduct_comm]
      _ = (InnerProductSpace.toDual ℝ Point (gradient (problem.constraint i) xStar)) p := by
            rw [InnerProductSpace.toDual_apply_apply]
      _ = fderiv ℝ (problem.constraint i) xStar p := by rw [hFDeriv]
      _ = fderiv ℝ (problem.toStandardPenaltyProblem.constraint i) xStar p := by
            simp [EqualityConstrainedProblem.toStandardPenaltyProblem]
      _ = problem.toStandardPenaltyProblem.linearizedConstraintPairing xStar p i := by
            rw [standardPenaltyLinearizedConstraintPairing_eq_fderiv_constraint
              problem.toStandardPenaltyProblem xStar p i]
  constructor
  · intro hOrth
    ext i
    -- Each active-constraint pairing is exactly the corresponding adjoint-Jacobian coordinate.
    rw [hCoord i]
    exact hOrth i (hActive i)
  · intro hAdjoint i _
    -- Read off the relevant adjoint-Jacobian coordinate from the zero vector equation.
    have hCoordZero :
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p) i = 0 := by
      have hCoordZero' := congrArg (fun v ↦ v i) hAdjoint
      simpa using hCoordZero'
    rw [← hCoord i]
    exact hCoordZero

/-- Helper for Chapter12 Theorem 12.8.1: the Jacobian matrix field `x ↦ A(x)` is continuous at
`xStar` once each equality constraint component is `C²`. -/
lemma constraintGradientMatrix_continuousAt
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    ContinuousAt problem.constraintGradientMatrix xStar := by
  -- Route correction: prove continuity entrywise from the continuous gradient fields rather than
  -- importing the heavier Chapter 12.1.4 file.
  refine continuousAt_pi.2 fun row ↦ ?_
  refine continuousAt_pi.2 fun col ↦ ?_
  have hConstraintContDiffAt :
      ContDiffAt ℝ 2 (problem.constraint col) xStar :=
    (hConstraintContDiff col).contDiffAt
  have hGradientContinuousAt :
      ContinuousAt (gradient (problem.constraint col)) xStar := by
    have hFderivContDiffAt :
        ContDiffAt ℝ 0 (fderiv ℝ (problem.constraint col)) xStar :=
      hConstraintContDiffAt.fderiv_right (by norm_num)
    have hGradientContDiffAt :
        ContDiffAt ℝ 0
          (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ (problem.constraint col))
          xStar := by
      -- A `C²` scalar constraint has a continuous derivative field, and the duality isometry
      -- converts that field to the gradient.
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp xStar
          hFderivContDiffAt
    change ContinuousAt
      (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ (problem.constraint col))
      xStar
    exact hGradientContDiffAt.continuousAt
  have hCoordinateContinuousAt :
      ContinuousAt (fun x : Point ↦ (gradient (problem.constraint col) x) row) xStar :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).continuousAt.comp
      hGradientContinuousAt
  -- The Jacobian entry is exactly the chosen gradient coordinate.
  simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply] using
    hCoordinateContinuousAt

/-- Helper for Chapter12 Theorem 12.8.1: the adjoint controls the component orthogonal to
`ker(A†)` whenever `A` has a uniform lower norm bound. -/
lemma adjointControls_kernelOrthogonalComponent
    (A : Multiplier →L[ℝ] Point)
    {γ : ℝ}
    (hγ_pos : 0 < γ)
    (hγ : ∀ y : Multiplier, γ * ‖y‖ ≤ ‖A y‖) :
    ∀ d : Point,
      γ * ‖d - ((A.adjoint.ker).starProjection d)‖ ≤ ‖A.adjoint d‖ := by
  -- Route correction: the orthogonal-component estimate is exactly the Chapter 12.6 bridge.
  exact
    eventually_adjoint_controls_kernel_orthogonal_component
      A hγ_pos hγ

/-- Helper for Chapter12 Theorem 12.8.1: when `Z` is an isometric parametrization of
`ker(A†)`, the reduced coordinate `Z† p` has exactly the norm of the kernel projection of `p`.
-/
lemma reducedNullMap_adjoint_norm_eq_starProjection_norm
    (A : Multiplier →L[ℝ] Point)
    (Z : Reduced →L[ℝ] Point)
    (hNull : IsReducedNullMap A Z)
    (hZ : Isometry Z)
    (p : Point) :
    ‖Z.adjoint p‖ = ‖((A.adjoint.ker).starProjection p)‖ := by
  let K : Submodule ℝ Point := A.adjoint.ker
  have hZAdjComp :
      Z.adjoint.comp Z = 1 := by
    -- The isometry hypothesis identifies `Z† ∘ Z` with the identity on reduced coordinates.
    exact (ContinuousLinearMap.isometry_iff_adjoint_comp_self Z).mp hZ
  have hRecover : ∀ u : Reduced, Z.adjoint (Z u) = u := by
    intro u
    simpa using congrArg (fun f : Reduced →L[ℝ] Reduced ↦ f u) hZAdjComp
  have hMem :
      Z (Z.adjoint p) ∈ K := by
    -- Every reduced coordinate lands in `ker(A†)` by the reduced-null-map property.
    exact LinearMap.mem_ker.mpr (hNull.mem_ker (Z.adjoint p))
  have hOrth :
      p - Z (Z.adjoint p) ∈ Kᗮ := by
    -- The residual is orthogonal to the whole kernel because `Z` parametrizes that kernel and
    -- `Z† (p - Z Z† p) = 0`.
    refine (Submodule.mem_orthogonal' K (p - Z (Z.adjoint p))).2 ?_
    intro q hq
    rcases hNull.eq_apply q (LinearMap.mem_ker.mp hq) with ⟨u, hu⟩
    have hResidualAdjoint :
        Z.adjoint (p - Z (Z.adjoint p)) = 0 := by
      calc
        Z.adjoint (p - Z (Z.adjoint p))
            = Z.adjoint p - Z.adjoint (Z (Z.adjoint p)) := by
                simp
        _ = Z.adjoint p - Z.adjoint p := by rw [hRecover (Z.adjoint p)]
        _ = 0 := by simp
    calc
      inner ℝ (p - Z (Z.adjoint p)) q
          = inner ℝ (p - Z (Z.adjoint p)) (Z u) := by rw [hu]
      _ = inner ℝ (Z.adjoint (p - Z (Z.adjoint p))) u := by
            simpa using
              (ContinuousLinearMap.adjoint_inner_left Z u (p - Z (Z.adjoint p))).symm
      _ = 0 := by simp [hResidualAdjoint]
  have hProj :
      K.starProjection p = Z (Z.adjoint p) :=
    K.eq_starProjection_of_mem_orthogonal hMem hOrth
  -- The projection vector is the image of the reduced coordinate, so the isometry transfers its
  -- norm back to the reduced space.
  calc
    ‖Z.adjoint p‖ = ‖Z (Z.adjoint p)‖ := by
      symm
      simpa [dist_eq_norm] using hZ.dist_eq (Z.adjoint p) 0
    _ = ‖K.starProjection p‖ := by rw [hProj]

/-- Helper for Chapter12 Theorem 12.8.1: when `Z` is an isometric parametrization of
`ker(A†)`, the lifted reduced coordinate `Z (Z† p)` is exactly the orthogonal projection of `p`
onto `ker(A†)`. -/
lemma reducedNullMap_apply_adjoint_eq_starProjection
    (A : Multiplier →L[ℝ] Point)
    (Z : Reduced →L[ℝ] Point)
    (hNull : IsReducedNullMap A Z)
    (hZ : Isometry Z)
    (p : Point) :
    Z (Z.adjoint p) = ((A.adjoint.ker).starProjection p) := by
  let K : Submodule ℝ Point := A.adjoint.ker
  have hZAdjComp :
      Z.adjoint.comp Z = 1 := by
    -- The isometry hypothesis identifies `Z† ∘ Z` with the identity on reduced coordinates.
    exact (ContinuousLinearMap.isometry_iff_adjoint_comp_self Z).mp hZ
  have hRecover : ∀ u : Reduced, Z.adjoint (Z u) = u := by
    intro u
    simpa using congrArg (fun f : Reduced →L[ℝ] Reduced ↦ f u) hZAdjComp
  have hMem :
      Z (Z.adjoint p) ∈ K := by
    -- Every reduced coordinate lands in `ker(A†)` by the reduced-null-map property.
    exact LinearMap.mem_ker.mpr (hNull.mem_ker (Z.adjoint p))
  have hOrth :
      p - Z (Z.adjoint p) ∈ Kᗮ := by
    -- The residual is orthogonal to the whole kernel because `Z` parametrizes that kernel and
    -- `Z† (p - Z Z† p) = 0`.
    refine (Submodule.mem_orthogonal' K (p - Z (Z.adjoint p))).2 ?_
    intro q hq
    rcases hNull.eq_apply q (LinearMap.mem_ker.mp hq) with ⟨u, hu⟩
    have hResidualAdjoint :
        Z.adjoint (p - Z (Z.adjoint p)) = 0 := by
      calc
        Z.adjoint (p - Z (Z.adjoint p))
            = Z.adjoint p - Z.adjoint (Z (Z.adjoint p)) := by
                simp
        _ = Z.adjoint p - Z.adjoint p := by rw [hRecover (Z.adjoint p)]
        _ = 0 := by simp
    calc
      inner ℝ (p - Z (Z.adjoint p)) q
          = inner ℝ (p - Z (Z.adjoint p)) (Z u) := by rw [hu]
      _ = inner ℝ (Z.adjoint (p - Z (Z.adjoint p))) u := by
            simpa using
              (ContinuousLinearMap.adjoint_inner_left Z u (p - Z (Z.adjoint p))).symm
      _ = 0 := by simp [hResidualAdjoint]
  symm
  exact K.eq_starProjection_of_mem_orthogonal hMem hOrth

/-- Helper for Chapter12 Theorem 12.8.1: if `Z` parametrizes `ker(Aᵀ)`, then the reduced adjoint
annihilates every vector in the range of `A`. -/
lemma reducedNullMap_adjoint_apply_image_eq_zero
    (A : Multiplier →L[ℝ] Point)
    (Z : Reduced →L[ℝ] Point)
    (hNull : IsReducedNullMap A Z)
    (y : Multiplier) :
    Z.adjoint (A y) = 0 := by
  -- Push the reduced adjoint across the inner product and spend the reduced-null-map kernel
  -- identity on the resulting source vector.
  apply ext_inner_left ℝ
  intro u
  calc
    inner ℝ u (Z.adjoint (A y)) = inner ℝ (Z u) (A y) := by
      simpa using (ContinuousLinearMap.adjoint_inner_right Z u (A y))
    _ = inner ℝ (A.adjoint (Z u)) y := by
          simpa using (ContinuousLinearMap.adjoint_inner_left A y (Z u)).symm
    _ = inner ℝ (0 : Multiplier) y := by
          simp [hNull.mem_ker u]
    _ = inner ℝ u 0 := by simp

/-- Helper for Chapter12 Theorem 12.8.1: once the Jacobian action is uniformly bounded below
near `xStar`, the current reduced coordinate together with the current constraint adjoint
uniformly control the full point norm along the iterate tail. -/
lemma iterateReducedConstraintPair_hasLowerBound_eventually
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (hx : Tendsto x atTop (nhds xStar))
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)) :
    ∃ κ > 0, ∀ᶠ k in atTop, ∀ p : Point,
      κ * ‖p‖ ≤
        ‖WithLp.toLp 2
            (((ZAt (x (k + 1))).adjoint p),
              (((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                p))‖ := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
      LinearMap.toContinuousLinearMap
  let A : Point → Multiplier →L[ℝ] Point := fun x ↦
    matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAcont : ContinuousAt A xStar := by
    -- Repackage the Jacobian matrix continuity as continuity of the current continuous linear map.
    exact
      hMatrixToCLMCont.continuousAt.comp
        (constraintGradientMatrix_continuousAt problem xStar hConstraintContDiff)
  have hxShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate tail once so the current-pair estimate lives at `k + 1`.
    refine Tendsto.congr' ?_ (hx.comp (Filter.tendsto_add_atTop_nat 1))
    exact Filter.Eventually.of_forall fun k ↦ rfl
  have hAstar : secondOrderCorrectionJacobianHasFullColumnRankAt A xStar := by
    -- The repackaged Jacobian field has the same limit map as the original statement.
    intro y1 y2 hEq
    exact h_fullColumnRank hEq
  rcases eventually_uniform_jacobian_norm_lower_bound
      (fun k ↦ x (k + 1)) xStar A hxShift hAcont hAstar with
    ⟨γ, hγ_pos, K, hγ⟩
  let κ : ℝ := min 1 γ / 2
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    positivity
  refine ⟨κ, hκ_pos, ?_⟩
  filter_upwards [Filter.eventually_atTop.2 ⟨K, fun k hk ↦ hγ hk⟩] with k hk p
  let Ak : Multiplier →L[ℝ] Point := A (x (k + 1))
  let Ksub : Submodule ℝ Point := Ak.adjoint.ker
  let proj : Point := Ksub.starProjection p
  let orth : Point := p - proj
  let pair : WithLp 2 (Reduced × Multiplier) :=
    WithLp.toLp 2 (((ZAt (x (k + 1))).adjoint p), Ak.adjoint p)
  let pairNorm : ℝ :=
    ‖pair‖
  have hPairFst :
      ‖(ZAt (x (k + 1))).adjoint p‖ ≤ pairNorm := by
    have hFst : dist pair.fst 0 ≤ dist pair 0 := pair.dist_fst_le 0
    simpa [pair, pairNorm] using hFst
  have hPairSnd :
      ‖Ak.adjoint p‖ ≤ pairNorm := by
    have hSnd : dist pair.snd 0 ≤ dist pair 0 := pair.dist_snd_le 0
    simpa [pair, pairNorm] using hSnd
  have hOrthBound :
      γ * ‖orth‖ ≤ ‖Ak.adjoint p‖ := by
    -- The Chapter 12.6 orthogonal-component estimate controls the non-kernel part of `p`.
    simpa [Ak, A, matrixToCLM, Ksub, orth, proj] using
      adjointControls_kernelOrthogonalComponent Ak hγ_pos hk p
  have hProjNorm :
      ‖(ZAt (x (k + 1))).adjoint p‖ = ‖proj‖ := by
    -- Replace the reduced coordinate norm by the kernel projection norm of the current Jacobian.
    simpa [Ak, A, matrixToCLM, Ksub, proj] using
      reducedNullMap_adjoint_norm_eq_starProjection_norm
        Ak
        (ZAt (x (k + 1)))
        ((h_stepDef (k + 1)).reducedNullMap)
        (hZAt_isometry (k + 1))
        p
  have hDecomp :
      p = proj + orth := by
    simp [orth, proj]
  have hNormSplit :
      ‖p‖ ≤ ‖proj‖ + ‖orth‖ := by
    calc
      ‖p‖ = ‖proj + orth‖ := by rw [hDecomp]
      _ ≤ ‖proj‖ + ‖orth‖ := norm_add_le _ _
  have hScaledProj :
      min 1 γ * ‖proj‖ ≤ ‖(ZAt (x (k + 1))).adjoint p‖ := by
    have hmin_le_one : min 1 γ ≤ 1 := min_le_left _ _
    calc
      min 1 γ * ‖proj‖ ≤ 1 * ‖proj‖ := by
        gcongr
      _ = ‖proj‖ := by ring
      _ = ‖(ZAt (x (k + 1))).adjoint p‖ := by rw [hProjNorm]
  have hScaledOrth :
      min 1 γ * ‖orth‖ ≤ ‖Ak.adjoint p‖ := by
    have hmin_le_gamma : min 1 γ ≤ γ := min_le_right _ _
    calc
      min 1 γ * ‖orth‖ ≤ γ * ‖orth‖ := by
        gcongr
      _ ≤ ‖Ak.adjoint p‖ := hOrthBound
  have hSumBound :
      min 1 γ * (‖proj‖ + ‖orth‖) ≤
        ‖(ZAt (x (k + 1))).adjoint p‖ + ‖Ak.adjoint p‖ := by
    nlinarith [hScaledProj, hScaledOrth]
  have hAvgLeMax :
      (‖(ZAt (x (k + 1))).adjoint p‖ + ‖Ak.adjoint p‖) / 2 ≤
        max ‖(ZAt (x (k + 1))).adjoint p‖ ‖Ak.adjoint p‖ := by
    by_cases hcase :
        ‖(ZAt (x (k + 1))).adjoint p‖ ≤ ‖Ak.adjoint p‖
    · rw [max_eq_right hcase]
      linarith
    · have hcase' : ‖Ak.adjoint p‖ ≤ ‖(ZAt (x (k + 1))).adjoint p‖ := le_of_not_ge hcase
      rw [max_eq_left hcase']
      linarith
  have hMaxLePair :
      max ‖(ZAt (x (k + 1))).adjoint p‖ ‖Ak.adjoint p‖ ≤ pairNorm := by
    exact max_le hPairFst hPairSnd
  -- The current product norm controls both the kernel projection and the orthogonal component,
  -- hence it controls the full point norm.
  have hκ_nonneg : 0 ≤ κ := hκ_pos.le
  calc
    κ * ‖p‖ ≤ κ * (‖proj‖ + ‖orth‖) := by
      exact mul_le_mul_of_nonneg_left hNormSplit hκ_nonneg
    _ = (min 1 γ / 2) * (‖proj‖ + ‖orth‖) := by rfl
    _ ≤
        (‖(ZAt (x (k + 1))).adjoint p‖ + ‖Ak.adjoint p‖) / 2 := by
          nlinarith [hSumBound]
    _ ≤ max ‖(ZAt (x (k + 1))).adjoint p‖ ‖Ak.adjoint p‖ := hAvgLeMax
    _ ≤ pairNorm := hMaxLePair
    _ =
        ‖WithLp.toLp 2
            (((ZAt (x (k + 1))).adjoint p),
              (((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                p))‖ := by
          simp [pairNorm, pair, Ak, A, matrixToCLM]

/-- Helper for Chapter12 Theorem 12.8.1: the stacked limit operator
`p ↦ (Z(x*)ᵀ W(x*, λ*) p, A(x*)ᵀ p)` has a uniform lower norm bound. This is the finite-
dimensional coercivity package behind the source nonsingularity claim `(12.8.37)`. -/
lemma reducedKktLimitOperator_hasLowerBound
    (problem : EqualityConstrainedProblem n m)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hZStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (h_sosc :
      problem.toStandardPenaltyProblem.SqpSecondOrderSufficientCondition xStar lambdaStar) :
    ∃ η > 0, ∀ p : Point,
      η * ‖p‖ ≤
        ‖WithLp.toLp 2
            (((ZAt xStar).adjoint
                (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar p)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p)‖ := by
  let AStar : Multiplier →ₗ[ℝ] Point := Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)
  let WStar : Point →L[ℝ] Point :=
    problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
  let T : Point →ₗ[ℝ] Reduced × Multiplier :=
    (((ZAt xStar).adjoint.comp WStar).toLinearMap).prod AStar.adjoint
  have hKerZero : ∀ p : Point, T p = 0 → p = 0 := by
    intro p hTp
    by_cases hp : p = 0
    · exact hp
    have hStack :
        ((ZAt xStar).adjoint (WStar p), AStar.adjoint p) = 0 := by
      -- Unfold the stacked operator once so the two component equations can be read off by
      -- projection.
      simpa [T, AStar, WStar] using hTp
    have hAp0 : AStar.adjoint p = 0 := by
      simpa using congrArg Prod.snd hStack
    have hAdjointContinuous :
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint.toContinuousLinearMap =
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint :=
      LinearMap.adjoint_toContinuousLinearMap
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
    have hAp0_cont :
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            p = 0 := by
      rw [← hAdjointContinuous]
      simpa using hAp0
    have hOrth :
        problem.toStandardPenaltyProblem.activeConstraintOrthogonal xStar p :=
      (standardPenaltyActiveOrthogonal_iff_constraintGradientAdjoint_eq_zero
        problem xStar p hConstraintContDiff).2 hAp0
    have hCurvature :
        0 < inner ℝ p (WStar p) := by
      -- Convert the SOSC quadratic form to the operator-style inner product used in the stacked
      -- kernel argument.
      simpa [WStar] using
        (show
          0 < problem.toStandardPenaltyProblem.lagrangianHessianQuadratic xStar lambdaStar p
          from h_sosc p hp hOrth)
    rcases hZStar_reducedNullMap.eq_apply p hAp0_cont with ⟨u, hu⟩
    have hZWp0 : (ZAt xStar).adjoint (WStar p) = 0 := by
      simpa using congrArg Prod.fst hStack
    have hInnerZero : inner ℝ p (WStar p) = 0 := by
      -- Represent `p` through the reduced-null map and push the inner product onto the reduced
      -- component, where the first stacked equation forces it to vanish.
      calc
        inner ℝ p (WStar p) = inner ℝ ((ZAt xStar) u) (WStar p) := by rw [hu]
        _ = inner ℝ u ((ZAt xStar).adjoint (WStar p)) := by
          simpa using (ContinuousLinearMap.adjoint_inner_right (ZAt xStar) u (WStar p)).symm
        _ = 0 := by simp [hZWp0]
    exact False.elim <| (ne_of_gt hCurvature) hInnerZero
  have hT_injective : Function.Injective T := by
    intro p q hpq
    have hSub : T (p - q) = 0 := by
      calc
        T (p - q) = T p - T q := by simp [map_sub]
        _ = 0 := by rw [hpq]; simp
    have hpq' : p - q = 0 := hKerZero (p - q) hSub
    exact sub_eq_zero.mp hpq'
  obtain ⟨K, hK_pos, hAnti⟩ :=
    (LinearMap.injective_iff_antilipschitz T).mp hT_injective
  let η : ℝ := ((K : ℝ)⁻¹)
  have hη_pos : 0 < η := by
    -- The finite-dimensional injectivity constant converts to a positive lower-bound constant.
    dsimp [η]
    positivity
  have hLowerProd : ∀ p : Point, η * ‖p‖ ≤ ‖T p‖ := by
    intro p
    have hAntiNorm : ‖p‖ ≤ (K : ℝ) * ‖T p‖ := by
      simpa [dist_eq_norm, map_zero, T] using hAnti.le_mul_dist p 0
    have hK_real_pos : 0 < (K : ℝ) := by positivity
    have hScaled :
        (K : ℝ)⁻¹ * ‖p‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖T p‖) := by
      exact mul_le_mul_of_nonneg_left hAntiNorm (by positivity)
    have hDiv : (K : ℝ)⁻¹ * ‖p‖ ≤ ‖T p‖ := by
      calc
        (K : ℝ)⁻¹ * ‖p‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖T p‖) := hScaled
        _ = ‖T p‖ := by
          field_simp [hK_real_pos.ne', mul_assoc]
    simpa [η, mul_comm, mul_left_comm, mul_assoc] using hDiv
  refine ⟨η, hη_pos, ?_⟩
  intro p
  let pair : WithLp 2 (Reduced × Multiplier) :=
    WithLp.toLp 2 (((ZAt xStar).adjoint (WStar p), AStar.adjoint p))
  have hStackNorm :
      ‖T p‖ ≤
        ‖WithLp.toLp 2
            (((ZAt xStar).adjoint (WStar p), AStar.adjoint p))‖ := by
    -- Compare the product norm with the canonical `L²`-product norm componentwise.
    rw [Prod.norm_def]
    refine max_le_iff.mpr ?_
    constructor
    · have hFst : dist pair.fst 0 ≤ dist pair 0 := pair.dist_fst_le 0
      simpa [pair, T, AStar, WStar] using hFst
    · have hSnd : dist pair.snd 0 ≤ dist pair 0 := pair.dist_snd_le 0
      simpa [pair, T, AStar, WStar] using hSnd
  calc
    η * ‖p‖ ≤ ‖T p‖ := hLowerProd p
    _ ≤
        ‖WithLp.toLp 2
            (((ZAt xStar).adjoint
                (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar p)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p)‖ := by
      simpa [AStar, WStar] using hStackNorm

/-- Helper for Chapter12 Theorem 12.8.1: once the denominator-zero compatibility is available,
the displayed two-step ratio is equivalent to the canonical little-`o` estimate on the shifted
iterate error. -/
lemma twoStepErrorRatio_tendsto_zero_iff_isLittleO
    (x : ℕ → Point)
    (xStar : Point)
    (hzero : ∀ᶠ k in atTop, x k = xStar → x (k + 2) = xStar) :
    Tendsto (fun k ↦ ‖x (k + 2) - xStar‖ / ‖x k - xStar‖) atTop (nhds (0 : ℝ)) ↔
      (fun k ↦ ‖x (k + 2) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
  -- Rewrite the two-step ratio through the Chapter 12 step owner, then invoke the generic
  -- denominator-safe bridge to little-`o`.
  have hzeroStep :
      ∀ᶠ k in atTop, x k = xStar → x k + twoStepDisplacement x k = xStar := by
    filter_upwards [hzero] with k hk hxk
    simpa [twoStepDisplacement_apply, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      hk hxk
  have hRatioEq :
      trialStepErrorRatio x (twoStepDisplacement x) xStar =
        fun k ↦ ‖x (k + 2) - xStar‖ / ‖x k - xStar‖ := by
    funext k
    simp [trialStepErrorRatio, twoStepDisplacement_apply, sub_eq_add_neg]
  simpa [HasSuperlinearlyConvergentStep, hRatioEq] using
    (hasSuperlinearlyConvergentStep_iff_isLittleO x (twoStepDisplacement x) xStar hzeroStep)

/-- Helper for Chapter12 Theorem 12.8.1: once the step norms are `O(‖x k - xStar‖)`, the update
formula makes the shifted iterate error `O(‖x k - xStar‖)` as well. -/
lemma iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO
    (x d : ℕ → Point)
    (xStar : Point)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
  rw [Asymptotics.isBigO_iff'] at hStepBigO
  rcases hStepBigO with ⟨C, hC_pos, hC⟩
  refine Asymptotics.IsBigO.of_bound (C + 1) ?_
  filter_upwards [hC] with k hk
  have hk' : ‖d k‖ ≤ C * ‖x k - xStar‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hC_pos.le (norm_nonneg _))] using hk
  -- Expand one iterate update and absorb the step term into the common denominator.
  have hbound : ‖x (k + 1) - xStar‖ ≤ (C + 1) * ‖x k - xStar‖ := by
    calc
      ‖x (k + 1) - xStar‖ = ‖(x k - xStar) + d k‖ := by
        simp [h_update k, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ ≤ ‖x k - xStar‖ + ‖d k‖ := norm_add_le _ _
      _ ≤ ‖x k - xStar‖ + C * ‖x k - xStar‖ := by
        linarith
      _ = (C + 1) * ‖x k - xStar‖ := by ring
  have hbound_nonneg : 0 ≤ (C + 1) * ‖x k - xStar‖ := by
    positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hbound_nonneg] using
    hbound

/-- Helper for Chapter12 Theorem 12.8.1: feasibility at `xStar` and the `C²` constraint
regularity make the equality-constraint residual `c(x_k)` at most linear in the iterate error.
-/
lemma constraintVector_isBigO_iterateError
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (hx : Tendsto x atTop (nhds xStar)) :
    (fun k ↦ ‖problem.constraintVector (x k)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
  let c : Point → Multiplier := problem.constraintVector
  have hcDiffAt : DifferentiableAt ℝ c xStar := by
    have hcoordDiffAt :
        DifferentiableAt ℝ (fun y : Point ↦ fun i : Fin m ↦ problem.constraint i y) xStar := by
      rw [differentiableAt_pi]
      intro i
      exact ((hConstraintContDiff i).contDiffAt.differentiableAt (by norm_num))
    have hToLpContDiffAt :
        ContDiffAt ℝ 1 (WithLp.toLp 2 : (Fin m → ℝ) → Multiplier)
          (fun i : Fin m ↦ problem.constraint i xStar) :=
      (PiLp.contDiff_toLp : ContDiff ℝ 1 (WithLp.toLp 2 : (Fin m → ℝ) → Multiplier)).contDiffAt
    have hToLpDiffAt :
        DifferentiableAt ℝ (WithLp.toLp 2 : (Fin m → ℝ) → Multiplier)
          (fun i : Fin m ↦ problem.constraint i xStar) :=
      hToLpContDiffAt.differentiableAt (by norm_num)
    -- Compose the coordinatewise constraint map with the canonical `toLp` packaging.
    change DifferentiableAt ℝ
      ((WithLp.toLp 2 : (Fin m → ℝ) → Multiplier) ∘
        fun y : Point ↦ fun i : Fin m ↦ problem.constraint i y) xStar
    exact hToLpDiffAt.comp xStar hcoordDiffAt
  have hcAtStar : c xStar = 0 := by
    -- Feasibility of the KKT point identifies the limit constraint vector with `0`.
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
  have hcBigONhds :
      (fun y : Point ↦ c y - c xStar) =O[nhds xStar] fun y ↦ y - xStar :=
    hcDiffAt.isBigO_sub
  have hcBigOAtTop :
      (fun k ↦ c (x k)) =O[atTop] fun k ↦ x k - xStar := by
    -- Reindex the local first-order bound along the convergent iterate sequence.
    refine (hcBigONhds.comp_tendsto hx).congr' ?_ (EventuallyEq.refl _ _)
    exact Filter.Eventually.of_forall fun k ↦ by simp [hcAtStar]
  exact hcBigOAtTop.norm_left.norm_right

/-- Helper for Chapter12 Theorem 12.8.1: the fixed-`λ*` Lagrangian gradient residual
`∇ f(x_k) - A(x_k) λ*` is at most linear in the iterate error. -/
lemma lagrangianGradientResidual_isBigO_iterateError
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hObjectiveContDiff : ContDiff ℝ 2 problem.objective)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (hx : Tendsto x atTop (nhds xStar)) :
    (fun k ↦
      ‖gradient problem.objective (x k) -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k)) lambdaStar‖) =O[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let lagrangianAt : Point → ℝ := fun y ↦ problem.lagrangian y lambdaStar
  have hConstraintSumContDiff :
      ContDiff ℝ 2 (fun y : Point ↦ ∑ i : Fin m, lambdaStar i * problem.constraint i y) := by
    refine ContDiff.sum fun i _ ↦ ?_
    exact contDiff_const.mul (hConstraintContDiff i)
  have hLagrangianContDiff : ContDiff ℝ 2 lagrangianAt := by
    -- The fixed-`λ*` Lagrangian inherits the source `C²` regularity from the objective and
    -- the equality constraints.
    simpa [lagrangianAt, EqualityConstrainedProblem.lagrangian_eq] using
      hObjectiveContDiff.sub hConstraintSumContDiff
  have hGradientDiffAt : DifferentiableAt ℝ (gradient lagrangianAt) xStar := by
    have hFDerivContDiffAt :
        ContDiffAt ℝ 1 (fderiv ℝ lagrangianAt) xStar :=
      hLagrangianContDiff.contDiffAt.fderiv_right (by norm_num)
    have hGradientContDiffAt :
        ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt) xStar := by
      exact
        (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
          xStar hFDerivContDiffAt
    -- Route correction: differentiate the gradient through `fderiv` and the duality isometry
    -- instead of unfolding the Euclidean coordinates of each gradient component.
    change DifferentiableAt ℝ
      (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt) xStar
    exact hGradientContDiffAt.differentiableAt (by norm_num)
  have hStationary :
      gradient lagrangianAt xStar = 0 := by
    simpa [lagrangianAt] using hKKT.stationarity
  have hGradientBigONhds :
      (fun y : Point ↦ gradient lagrangianAt y - gradient lagrangianAt xStar) =O[nhds xStar]
        fun y ↦ y - xStar :=
    hGradientDiffAt.isBigO_sub
  have hGradientBigOAtTop :
      (fun k ↦ gradient lagrangianAt (x k)) =O[atTop] fun k ↦ x k - xStar := by
    -- Compose the local first-order gradient bound with the iterate convergence.
    refine (hGradientBigONhds.comp_tendsto hx).congr' ?_ (EventuallyEq.refl _ _)
    exact Filter.Eventually.of_forall fun k ↦ by simp [hStationary]
  have hRewrite :
      ∀ k,
        gradient lagrangianAt (x k) =
          gradient problem.objective (x k) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k)) lambdaStar := by
    intro k
    -- Rewrite the fixed-`λ*` Lagrangian gradient through the Jacobian action `A(x_k) λ*`.
    simpa [lagrangianAt] using
      gradient_lagrangian_eq_objective_sub_constraintGradientMatrix
        problem (x k) lambdaStar hObjectiveContDiff hConstraintContDiff
  exact (hGradientBigOAtTop.congr hRewrite (fun _ ↦ rfl)).norm_left.norm_right

/-- Helper for Chapter12 Theorem 12.8.1: the adjoint Jacobian coordinate is exactly the
linearized equality-constraint pairing at `xStar`. -/
lemma constraintGradientAdjoint_apply_eq_linearizedConstraintPairing
    (problem : EqualityConstrainedProblem n m)
    (xStar p : Point)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (i : Fin m) :
    (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
        p) i =
      problem.toStandardPenaltyProblem.linearizedConstraintPairing xStar p i := by
  have hAdjointContinuous :
      ContinuousLinearMap.adjoint
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        =
        LinearMap.toContinuousLinearMap
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint) := by
    -- Replace the continuous-linear-map adjoint by the underlying linear adjoint once so the
    -- transpose-matrix normal form can be reused verbatim.
    rw [← LinearMap.adjoint_toContinuousLinearMap
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))]
  have hAdj :
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar).transpose := by
    -- The Euclidean adjoint of the Jacobian matrix is the transpose matrix action.
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint
        (problem.constraintGradientMatrix xStar)).symm
  have hGrad :
      HasGradientAt (problem.constraint i) (gradient (problem.constraint i) xStar) xStar := by
    -- A `C²` scalar constraint has the expected gradient at `xStar`.
    exact ((hConstraintContDiff i).contDiffAt.differentiableAt (by norm_num)).hasGradientAt
  have hFDeriv :
      fderiv ℝ (problem.constraint i) xStar =
        InnerProductSpace.toDual ℝ Point (gradient (problem.constraint i) xStar) := by
    -- Record the Fréchet derivative in the dual form used by the coordinate pairing proof.
    simpa using hGrad.hasFDerivAt.fderiv
  -- Route correction: keep the Jacobian adjoint in the transpose-matrix normal form, then
  -- finish with the existing Chapter 10 derivative pairing lemma.
  calc
    (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
          p) i
        = ((LinearMap.toContinuousLinearMap
              ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint)) p) i := by
            rw [hAdjointContinuous]
    _ = ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p) i := by
          rfl
    _ = ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar).transpose) p) i := by
          rw [hAdj]
    _ = ((problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp) i := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ = dotProduct ((gradient (problem.constraint i) xStar).ofLp) p.ofLp := by
          simp only [EqualityConstrainedProblem.constraintGradientMatrix_apply, Matrix.mulVec,
            dotProduct, Matrix.transpose_apply]
    _ = inner ℝ (gradient (problem.constraint i) xStar) p := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial]
          rw [dotProduct_comm]
    _ = (InnerProductSpace.toDual ℝ Point (gradient (problem.constraint i) xStar)) p := by
          rw [InnerProductSpace.toDual_apply_apply]
    _ = fderiv ℝ (problem.constraint i) xStar p := by
          rw [hFDeriv]
    _ = fderiv ℝ (problem.toStandardPenaltyProblem.constraint i) xStar p := by
          rfl
    _ = problem.toStandardPenaltyProblem.linearizedConstraintPairing xStar p i := by
          rw [standardPenaltyLinearizedConstraintPairing_eq_fderiv_constraint
            problem.toStandardPenaltyProblem xStar p i]

/-- Helper for Chapter12 Theorem 12.8.1: the derivative of the equality-constraint vector at
`xStar` is the adjoint Jacobian action `A(xStar)ᵀ`. -/
lemma constraintVector_hasFDerivAt_constraintGradientAdjoint
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    HasFDerivAt
      problem.constraintVector
      (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint)
      xStar := by
  let coordDeriv : Point →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) xStar
  have hCoord :
      HasFDerivAt (fun y : Point ↦ fun i : Fin m ↦ problem.constraint i y) coordDeriv xStar := by
    -- Differentiate the packaged coordinate family constraint-by-constraint.
    rw [hasFDerivAt_pi]
    intro i
    have hGrad :
        HasGradientAt (problem.constraint i) (gradient (problem.constraint i) xStar) xStar := by
      -- Each scalar constraint coordinate is differentiable at `xStar` under the `C²`
      -- hypothesis.
      exact ((hConstraintContDiff i).contDiffAt.differentiableAt (by norm_num)).hasGradientAt
    have hFDeriv :
        fderiv ℝ (problem.constraint i) xStar =
          InnerProductSpace.toDual ℝ Point (gradient (problem.constraint i) xStar) := by
      -- Match the coordinate derivative with the concrete `fderiv` spelling used in
      -- `coordDeriv`.
      simpa using hGrad.hasFDerivAt.fderiv
    exact hGrad.hasFDerivAt.congr_fderiv hFDeriv.symm
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → Multiplier)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
        (fun i : Fin m ↦ problem.constraint i xStar) :=
    PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦ problem.constraint i xStar)
  have hComp :
      HasFDerivAt
        problem.constraintVector
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv)
        xStar := by
    -- Compose the coordinate derivative with the canonical `WithLp.toLp` packaging.
    change HasFDerivAt
      (((WithLp.toLp 2 : (Fin m → ℝ) → Multiplier) ∘ fun y : Point ↦ fun i : Fin m ↦
          problem.constraint i y))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        coordDeriv)
      xStar
    simpa [Function.comp] using hToLp.comp xStar hCoord
  have hDerivEq :
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv) =
        ContinuousLinearMap.adjoint
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap) := by
    -- Rewrite the packaged derivative coordinatewise using the adjoint-Jacobian pairing lemma.
    ext p i
    calc
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
            coordDeriv) p) i
          = (fderiv ℝ (problem.constraint i) xStar) p := by
              simp [coordDeriv]
      _ = problem.toStandardPenaltyProblem.linearizedConstraintPairing xStar p i := by
            simpa [EqualityConstrainedProblem.toStandardPenaltyProblem] using
              (standardPenaltyLinearizedConstraintPairing_eq_fderiv_constraint
                problem.toStandardPenaltyProblem xStar p i).symm
      _ =
          (ContinuousLinearMap.adjoint
              ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
              p) i := by
                symm
                exact
                  constraintGradientAdjoint_apply_eq_linearizedConstraintPairing
                    problem xStar p hConstraintContDiff i
  exact hComp.congr_fderiv hDerivEq

/-- Helper for Chapter12 Theorem 12.8.1: the fixed-`λ*` Lagrangian gradient has Fréchet
derivative `W(xStar, λ*)` at `xStar`. -/
lemma lagrangianGradient_hasFDerivAt_lagrangianHessianAt
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hObjectiveContDiff : ContDiff ℝ 2 problem.objective)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    HasFDerivAt
      (gradient (fun y : Point ↦ problem.lagrangian y lambdaStar))
      (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar)
      xStar := by
  let lagrangianAt : Point → ℝ := fun y ↦ problem.lagrangian y lambdaStar
  have hConstraintSumContDiff :
      ContDiff ℝ 2 (fun y : Point ↦ ∑ i : Fin m, lambdaStar i * problem.constraint i y) := by
    -- The fixed multiplier only scales and sums the `C²` scalar constraints.
    refine ContDiff.sum fun i _ ↦ ?_
    exact contDiff_const.mul (hConstraintContDiff i)
  have hLagrangianContDiff : ContDiff ℝ 2 lagrangianAt := by
    -- The equality-constrained Lagrangian inherits the source `C²` regularity.
    simpa [lagrangianAt, EqualityConstrainedProblem.lagrangian_eq] using
      hObjectiveContDiff.sub hConstraintSumContDiff
  have hGradientDiffAt : DifferentiableAt ℝ (gradient lagrangianAt) xStar := by
    have hFDerivContDiffAt :
        ContDiffAt ℝ 1 (fderiv ℝ lagrangianAt) xStar :=
      hLagrangianContDiff.contDiffAt.fderiv_right (by norm_num)
    have hGradientContDiffAt :
        ContDiffAt ℝ 1
          (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt) xStar := by
      -- Differentiate the gradient through `fderiv` and then transport it back with the Riesz
      -- isometry, matching the stable route already used earlier in this file.
      exact
        (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
          xStar hFDerivContDiffAt
    change DifferentiableAt ℝ
      (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt) xStar
    exact hGradientContDiffAt.differentiableAt (by norm_num)
  have hFDeriv :
      HasFDerivAt
        (gradient lagrangianAt)
        (fderiv ℝ (gradient lagrangianAt) xStar)
        xStar :=
    -- Normalize the derivative spelling to `fderiv` before comparing with `W(xStar, λ*)`.
    hGradientDiffAt.hasFDerivAt
  have hTarget :
      problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar =
        fderiv ℝ (gradient lagrangianAt) xStar := by
    -- The Chapter 12 Hessian owner is exactly the Fréchet derivative of the fixed-`λ*`
    -- Lagrangian gradient.
    ext d i
    change ((problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar) d) i =
      ((fderiv ℝ
          (gradient fun y : Point ↦ problem.toStandardPenaltyProblem.lagrangian y lambdaStar)
          xStar) d) i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) <|
      by
        simpa [lagrangianAt, StandardPenaltyProblem.lagrangian_eq,
          EqualityConstrainedProblem.lagrangian_eq] using
          (StandardPenaltyProblem.lagrangianHessianAt_apply
            problem.toStandardPenaltyProblem xStar lambdaStar d)
  exact hFDeriv.congr_fderiv hTarget.symm

/-- Helper for Chapter12 Theorem 12.8.1: the shifted constraint-vector Taylor remainder at
`xStar` is little-`o` of the current iterate error. -/
lemma constraintVectorResidual_linearization_isLittleO_iterateError
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            (x (k + 1) - xStar)) -
          problem.constraintVector (x (k + 1))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  have hConstraintDeriv :
      HasFDerivAt
        problem.constraintVector
        (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint)
        xStar :=
    constraintVector_hasFDerivAt_constraintGradientAdjoint
      problem xStar hConstraintContDiff
  have hFeasible :
      problem.constraintVector xStar = 0 := by
    -- Feasibility of the KKT point collapses the base constraint vector to zero.
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
  have hShift :
      Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate sequence once before composing the local Taylor remainder.
    exact hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO x d xStar h_update hStepBigO
  have hRemainderNhds :
      (fun y : Point ↦
        problem.constraintVector y -
          (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            (y - xStar))) =o[nhds xStar]
        fun y : Point ↦ y - xStar := by
    -- Use the Fréchet derivative remainder once and simplify the base constraint value with
    -- feasibility at `xStar`.
    simpa [hFeasible] using hConstraintDeriv.isLittleO
  have hRemainderAtTop :
      (fun k ↦
        problem.constraintVector (x (k + 1)) -
          (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            (x (k + 1) - xStar))) =o[atTop]
        fun k ↦ x (k + 1) - xStar := by
    -- Reindex the local remainder along the shifted iterate tail.
    refine (hRemainderNhds.comp_tendsto hShift).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hSwap :
      ∀ k : ℕ,
        ‖problem.constraintVector (x (k + 1)) -
            (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
              (x (k + 1) - xStar))‖ =
          ‖(((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
                (x (k + 1) - xStar)) -
              problem.constraintVector (x (k + 1))‖ := by
    intro k
    -- Rewrite the final norm through the negated remainder so the helper matches the source
    -- spelling `A(x*)ᵀ e_(k+1) - c_(k+1)`.
    calc
      ‖problem.constraintVector (x (k + 1)) -
          (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            (x (k + 1) - xStar))‖
          =
            ‖-((((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
                (x (k + 1) - xStar)) -
              problem.constraintVector (x (k + 1)))‖ := by
              congr 1
              abel
      _ =
          ‖(((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
                (x (k + 1) - xStar)) -
              problem.constraintVector (x (k + 1))‖ := by
              rw [norm_neg]
  exact
    ((hRemainderAtTop.norm_left.norm_right).congr hSwap (fun _ ↦ rfl)).trans_isBigO
      hIterateBigO

/-- Helper for Chapter12 Theorem 12.8.1: the bundled adjoint Jacobian field is continuous at
`xStar` in the exact owner spelling used by the second-coordinate source decomposition. -/
lemma constraintGradientAdjointField_continuousAt
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    ContinuousAt
      (fun y : Point ↦
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix y)).toContinuousLinearMap).adjoint)
      xStar := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
      LinearMap.toContinuousLinearMap
  let A : Point → Multiplier →L[ℝ] Point := fun y ↦
    matrixToCLM (problem.constraintGradientMatrix y)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAcont : ContinuousAt A xStar := by
    -- Repackage matrix continuity as continuity of the Jacobian viewed as a continuous linear
    -- map so the adjoint continuity can be applied once.
    exact
      hMatrixToCLMCont.continuousAt.comp
        (constraintGradientMatrix_continuousAt problem xStar hConstraintContDiff)
  -- Route correction: package the adjoint continuity at the owner level instead of repeatedly
  -- rewriting through `toContinuousLinearMap` and matrix transpose inside the main proof.
  show ContinuousAt ((fun T : Multiplier →L[ℝ] Point ↦ T.adjoint) ∘ A) xStar
  simpa [A, matrixToCLM, Function.comp] using
    ((ContinuousLinearMap.adjoint.continuous).continuousAt.comp hAcont)

/-- Helper for Chapter12 Theorem 12.8.1: the current-vs-star adjoint Jacobian perturbation,
applied only to the small step `d_(k+1)`, is little-`o` of the current iterate error. -/
lemma constraintGradientAdjointPerturbation_apply_isLittleO_iterateError
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (xStar : Point)
    (hConstraintContDiff : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖((((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint -
              ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint)
            (d (k + 1)))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
      LinearMap.toContinuousLinearMap
  let A : Point → Multiplier →L[ℝ] Point := fun y ↦
    matrixToCLM (problem.constraintGradientMatrix y)
  have hShift :
      Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate sequence once so the perturbation acts on the same stage as
    -- the reduced-Hessian step equation.
    exact hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO x d xStar h_update hStepBigO
  have hShiftStepBigO :
      (fun k ↦ ‖d (k + 1)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- Shift the step bound and then normalize the denominator back to the current iterate error.
    exact
      (hStepBigO.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).trans hIterateBigO
  have hAdjCont :
      ContinuousAt (fun y : Point ↦ (A y).adjoint) xStar := by
    simpa [A, matrixToCLM] using
      constraintGradientAdjointField_continuousAt problem xStar hConstraintContDiff
  have hOpTendstoZero :
      Tendsto (fun y : Point ↦ ‖(A xStar).adjoint - (A y).adjoint‖) (nhds xStar) (nhds (0 : ℝ)) := by
    have hSubCont :
        ContinuousAt (fun y : Point ↦ (A xStar).adjoint - (A y).adjoint) xStar :=
      continuousAt_const.sub hAdjCont
    simpa using hSubCont.norm.tendsto
  have hOpLittleO :
      (fun y : Point ↦ ‖(A xStar).adjoint - (A y).adjoint‖) =o[nhds xStar]
        (fun _ : Point ↦ (1 : ℝ)) := by
    -- A continuous operator field has vanishing operator-norm difference against the constant
    -- function `1`.
    exact (isLittleO_one_iff ℝ).2 hOpTendstoZero
  have hOpAtTop :
      (fun k ↦ ‖(A xStar).adjoint - (A (x (k + 1))).adjoint‖) =o[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
    -- Reindex the operator-norm perturbation along the shifted iterate tail.
    refine (hOpLittleO.comp_tendsto hShift).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hProduct :
      (fun k ↦ ‖(A xStar).adjoint - (A (x (k + 1))).adjoint‖ * ‖d (k + 1)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    by simpa using hOpAtTop.mul_isBigO hShiftStepBigO
  -- Apply the operator-norm bound pointwise and spend the already-recorded scalar product
  -- estimate.
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hProduct.bound hc] with k hk
  have hApplyBound :
      ‖((A xStar).adjoint - (A (x (k + 1))).adjoint) (d (k + 1))‖ ≤
        ‖(A xStar).adjoint - (A (x (k + 1))).adjoint‖ * ‖d (k + 1)‖ := by
    exact ((A xStar).adjoint - (A (x (k + 1))).adjoint).le_opNorm (d (k + 1))
  have hk' :
      ‖(A xStar).adjoint - (A (x (k + 1))).adjoint‖ * ‖d (k + 1)‖ ≤
        c * ‖x k - xStar‖ := by
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  simpa [A, matrixToCLM, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hApplyBound.trans hk'

/-- Helper for Chapter12 Theorem 12.8.1: the shifted fixed-`λ*` Lagrangian gradient remainder
stays little-`o` after applying the current reduced adjoint because that adjoint is just an
orthogonal projection onto the current nullspace. -/
lemma reducedGradientResidualCoordinate_isLittleO_iterateError
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (hGradientLinearization :
      (fun k ↦
        ‖gradient problem.objective (x (k + 1)) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
            problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
              (x (k + 1) - xStar)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(ZAt (x (k + 1))).adjoint
          (gradient problem.objective (x (k + 1)) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
            problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
              (x (k + 1) - xStar))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hGradientLinearization.bound hc] with k hk
  let Ak : Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap)
  let residual : Point :=
    gradient problem.objective (x (k + 1)) -
      Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
      problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
        (x (k + 1) - xStar)
  let Ksub : Submodule ℝ Point := Ak.adjoint.ker
  have hReducedResidual :
      ‖(ZAt (x (k + 1))).adjoint residual‖ ≤ ‖residual‖ := by
    -- Replace the reduced coordinate norm by the norm of the current kernel projection and then
    -- bound that projection by the ambient residual norm.
    calc
      ‖(ZAt (x (k + 1))).adjoint residual‖ = ‖Ksub.starProjection residual‖ := by
        simpa [Ak, Ksub, residual] using
          reducedNullMap_adjoint_norm_eq_starProjection_norm
            Ak
            (ZAt (x (k + 1)))
            ((h_stepDef (k + 1)).reducedNullMap)
            (hZAt_isometry (k + 1))
            residual
      _ ≤ ‖residual‖ := Ksub.norm_starProjection_apply_le residual
  have hk' :
      ‖residual‖ ≤ c * ‖x k - xStar‖ := by
    simpa [residual, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  -- Spend the scalar little-`o` bound only after reducing the current adjoint to a projection.
  simpa [residual, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hReducedResidual.trans hk'

/-- Helper for Chapter12 Theorem 12.8.1: the Chapter 10 multiplier packaged by
`SecondOrderSufficientCondition` is exactly a Chapter 12 equality-constrained KKT point. -/
lemma kktPoint_of_secondOrderSufficientCondition
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar) :
    problem.IsKKTPoint xStar lambdaStar := by
  -- Unpack the equality-only Chapter 10 multiplier and read off feasibility and stationarity in
  -- the native Chapter 12 owner.
  rcases
      (problem.toStandardPenaltyProblem.isLagrangeMultiplier_iff xStar lambdaStar).1
        hSecondOrderSufficient.isLagrangeMultiplier with
    ⟨hFeasible, _, _, hStationary, _⟩
  have hPenaltyLagrangianEq :
      (fun x : Point ↦ problem.toStandardPenaltyProblem.lagrangian x lambdaStar) =
        fun x : Point ↦ problem.lagrangian x lambdaStar := by
    funext x
    rw [StandardPenaltyProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
    simp [EqualityConstrainedProblem.toStandardPenaltyProblem]
  refine ⟨?_, ?_⟩
  · -- Feasibility for the equality-only penalty bridge is exactly feasibility for `problem`.
    exact (problem.mem_toStandardPenaltyProblem_iff xStar).1 hFeasible
  · -- The penalty and equality-constrained Lagrangians agree definitionally.
    simpa [hPenaltyLagrangianEq] using hStationary

/-- Helper for Chapter12 Theorem 12.8.1: for the equality-only standard-penalty bridge, the
Chapter 10 second-order sufficient condition implies the Chapter 12 SQP version. -/
lemma sqpSecondOrderSufficientCondition_of_secondOrderSufficientCondition
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar) :
    problem.toStandardPenaltyProblem.SqpSecondOrderSufficientCondition xStar lambdaStar := by
  have hToLpDiffAt :
      DifferentiableAt ℝ (WithLp.toLp 2 : (Fin n → ℝ) → Point) xStar.ofLp :=
    (PiLp.hasFDerivAt_toLp 2 xStar.ofLp).differentiableAt
  intro p hp hOrth
  -- Translate the Chapter 12 active-orthogonality condition into the Chapter 10 linearized
  -- feasible-direction owner and then use the stored positive-curvature field.
  have hLinearized :
      p ∈ problem.toStandardPenaltyProblem.linearizedFeasibleDirectionSet xStar := by
    rw [StandardPenaltyProblem.mem_linearizedFeasibleDirectionSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (kktPoint_of_secondOrderSufficientCondition problem xStar lambdaStar
        hSecondOrderSufficient).feasible |>
        (problem.mem_toStandardPenaltyProblem_iff xStar).2
    · intro i _
      change DifferentiableAt ℝ ((problem.constraint i) ∘ WithLp.toLp 2) xStar.ofLp
      exact
        ((hSecondOrderSufficient.constraint_contDiffAt i).differentiableAt
          (show (2 : WithTop ℕ∞) ≠ 0 by norm_num)).comp xStar.ofLp hToLpDiffAt
    · intro i hi
      -- In the equality-only bridge every constraint is active, so the orthogonality condition
      -- gives the required linearized equality equation.
      exact hOrth i <| (StandardPenaltyProblem.mem_activeConstraintSet_iff_eq_or_mem_activeIneqIndexSet
        problem.toStandardPenaltyProblem xStar i).2 (Or.inl hi)
    · intro i hi
      -- The equality-only bridge has no inequality block.
      exact (Nat.not_le_of_lt i.2 hi).elim
  exact hSecondOrderSufficient.lagrangianHessianQuadratic_pos p hLinearized hp

/-- Helper for Chapter12 Theorem 12.8.1: pointwise `C²` regularity at `x` is enough to rewrite
the equality-constrained Lagrangian gradient as `∇ f(x) - A(x) λ`. -/
lemma gradient_lagrangian_eq_objective_sub_constraintGradientMatrixAt
    (problem : EqualityConstrainedProblem n m)
    (x : Point)
    (lam : Multiplier)
    (hObjectiveC2At : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2At : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    gradient (fun y : Point ↦ problem.lagrangian y lam) x =
      gradient problem.objective x -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
  let standard := problem.toStandardPenaltyProblem
  let constrained := standard.toConstrainedOptimizationProblem
  have hToLp : ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → Point) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  have hBridgeData :
      ContDiffAt ℝ 2 constrained.objective x.ofLp ∧
        ∀ i, ContDiffAt ℝ 2 (constrained.constraint i) x.ofLp := by
    constructor
    · change ContDiffAt ℝ 2 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [constrained, Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveC2At.comp x.ofLp hToLp
    · intro i
      change ContDiffAt ℝ 2 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [constrained, Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintC2At i).comp x.ofLp hToLp
  have hObjectiveDiff : DifferentiableAt ℝ constrained.objective x.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients : constrained.HasConstraintGradientsAt x.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      constrained x.ofLp lam.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      constrained.euclideanObjective = problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m, constrained.euclideanConstraint i = problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      constrained.euclideanLagrangian lam.ofLp =
        fun y : Point ↦ problem.lagrangian y lam := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the transported Euclidean Lagrangian back to the Chapter 12 owner.
    rw [ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
    simp [constrained, standard, StandardPenaltyProblem.toConstrainedOptimizationProblem,
      EqualityConstrainedProblem.toStandardPenaltyProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  -- Rewrite the Euclidean bridge identity into the native Chapter 12 Jacobian action.
  simpa [EqualityConstrainedProblem.toStandardPenaltyProblem,
    EqualityConstrainedProblem.lagrangian_eq,
    EqualityConstrainedProblem.constraintGradientCombination_eq,
    constraintGradientMatrix_mul_eq_constraintGradientCombination]
    using hGradientEq

/-- Helper for Chapter12 Theorem 12.8.1: pointwise `C²` regularity at `xStar` identifies the
adjoint Jacobian coordinate with the linearized equality-constraint pairing. -/
lemma constraintGradientAdjoint_apply_eq_linearizedConstraintPairingAt
    (problem : EqualityConstrainedProblem n m)
    (xStar p : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (i : Fin m) :
    (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
        p) i =
      problem.toStandardPenaltyProblem.linearizedConstraintPairing xStar p i := by
  have hAdjointContinuous :
      ContinuousLinearMap.adjoint
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap) =
        LinearMap.toContinuousLinearMap
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint) := by
    rw [← LinearMap.adjoint_toContinuousLinearMap
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))]
  have hAdj :
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar).transpose := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint
        (problem.constraintGradientMatrix xStar)).symm
  have hGrad :
      HasGradientAt (problem.constraint i) (gradient (problem.constraint i) xStar) xStar := by
    exact ((hConstraintContDiffAt i).differentiableAt (by norm_num)).hasGradientAt
  have hFDeriv :
      fderiv ℝ (problem.constraint i) xStar =
        InnerProductSpace.toDual ℝ Point (gradient (problem.constraint i) xStar) := by
    simpa using hGrad.hasFDerivAt.fderiv
  calc
    (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
          p) i
        = ((LinearMap.toContinuousLinearMap
              ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint)) p) i := by
            rw [hAdjointContinuous]
    _ = ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p) i := by
          rfl
    _ = ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar).transpose) p) i := by
          rw [hAdj]
    _ = ((problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp) i := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ = dotProduct ((gradient (problem.constraint i) xStar).ofLp) p.ofLp := by
          simp only [EqualityConstrainedProblem.constraintGradientMatrix_apply, Matrix.mulVec,
            dotProduct, Matrix.transpose_apply]
    _ = inner ℝ (gradient (problem.constraint i) xStar) p := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial]
          rw [dotProduct_comm]
    _ = (InnerProductSpace.toDual ℝ Point (gradient (problem.constraint i) xStar)) p := by
          rw [InnerProductSpace.toDual_apply_apply]
    _ = fderiv ℝ (problem.constraint i) xStar p := by
          rw [hFDeriv]
    _ = fderiv ℝ (problem.toStandardPenaltyProblem.constraint i) xStar p := by
          rfl
    _ = problem.toStandardPenaltyProblem.linearizedConstraintPairing xStar p i := by
          rw [standardPenaltyLinearizedConstraintPairing_eq_fderiv_constraint
            problem.toStandardPenaltyProblem xStar p i]

/-- Helper for Chapter12 Theorem 12.8.1: under pointwise `C²` regularity at `xStar`, the
active-constraint orthogonality condition is exactly `A(xStar)ᵀ p = 0`. -/
lemma standardPenaltyActiveOrthogonal_iff_constraintGradientAdjoint_eq_zeroAt
    (problem : EqualityConstrainedProblem n m)
    (xStar p : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar) :
    problem.toStandardPenaltyProblem.activeConstraintOrthogonal xStar p ↔
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p = 0 := by
  have hActive :
      ∀ i : Fin m, i ∈ problem.toStandardPenaltyProblem.activeConstraintSet xStar := by
    intro i
    rw [StandardPenaltyProblem.mem_activeConstraintSet_iff_eq_or_mem_activeIneqIndexSet]
    exact Or.inl i.2
  constructor
  · intro hOrth
    ext i
    change
      (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
        p) i = 0
    rw [constraintGradientAdjoint_apply_eq_linearizedConstraintPairingAt
      problem xStar p hConstraintContDiffAt i]
    exact hOrth i (hActive i)
  · intro hAdjoint i _
    have hCoordZero :
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p) i = 0 := by
      have hCoordZero' := congrArg (fun v ↦ v i) hAdjoint
      simpa using hCoordZero'
    rw [← constraintGradientAdjoint_apply_eq_linearizedConstraintPairingAt
      problem xStar p hConstraintContDiffAt i]
    exact hCoordZero

/-- Helper for Chapter12 Theorem 12.8.1: the fixed stacked limit operator
`p ↦ (Z(x*)ᵀ W(x*, λ*) p, A(x*)ᵀ p)` still has a uniform lower norm bound when only the
pointwise `C²` data at `xStar` are used. -/
lemma reducedKktLimitOperator_hasLowerBoundAt
    (problem : EqualityConstrainedProblem n m)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hZStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (h_sosc :
      problem.toStandardPenaltyProblem.SqpSecondOrderSufficientCondition xStar lambdaStar) :
    ∃ η > 0, ∀ p : Point,
      η * ‖p‖ ≤
        ‖WithLp.toLp 2
            (((ZAt xStar).adjoint
                (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar p)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p)‖ := by
  let AStar : Multiplier →ₗ[ℝ] Point := Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)
  let WStar : Point →L[ℝ] Point :=
    problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
  let T : Point →ₗ[ℝ] Reduced × Multiplier :=
    (((ZAt xStar).adjoint.comp WStar).toLinearMap).prod AStar.adjoint
  have hKerZero : ∀ p : Point, T p = 0 → p = 0 := by
    intro p hTp
    by_cases hp : p = 0
    · exact hp
    have hStack :
        ((ZAt xStar).adjoint (WStar p), AStar.adjoint p) = 0 := by
      -- Unfold the stacked operator once so the two component equations can be read off by
      -- projection.
      simpa [T, AStar, WStar] using hTp
    have hAp0 : AStar.adjoint p = 0 := by
      simpa using congrArg Prod.snd hStack
    have hAdjointContinuous :
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint.toContinuousLinearMap =
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint :=
      LinearMap.adjoint_toContinuousLinearMap
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
    have hAp0_cont :
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            p = 0 := by
      rw [← hAdjointContinuous]
      simpa using hAp0
    have hOrth :
        problem.toStandardPenaltyProblem.activeConstraintOrthogonal xStar p :=
      (standardPenaltyActiveOrthogonal_iff_constraintGradientAdjoint_eq_zeroAt
        problem xStar p hConstraintContDiffAt).2 hAp0
    have hCurvature :
        0 < inner ℝ p (WStar p) := by
      -- Convert the SQP SOSC quadratic form to the operator-style inner product used in the
      -- stacked kernel argument.
      simpa [WStar] using
        (show
          0 < problem.toStandardPenaltyProblem.lagrangianHessianQuadratic xStar lambdaStar p
          from h_sosc p hp hOrth)
    rcases hZStar_reducedNullMap.eq_apply p hAp0_cont with ⟨u, hu⟩
    have hZWp0 : (ZAt xStar).adjoint (WStar p) = 0 := by
      simpa using congrArg Prod.fst hStack
    have hInnerZero : inner ℝ p (WStar p) = 0 := by
      -- Represent `p` through the fixed reduced-null map and push the inner product onto the
      -- reduced component, where the first stacked equation forces it to vanish.
      calc
        inner ℝ p (WStar p) = inner ℝ ((ZAt xStar) u) (WStar p) := by rw [hu]
        _ = inner ℝ u ((ZAt xStar).adjoint (WStar p)) := by
          simpa using (ContinuousLinearMap.adjoint_inner_right (ZAt xStar) u (WStar p)).symm
        _ = 0 := by simp [hZWp0]
    exact False.elim <| (ne_of_gt hCurvature) hInnerZero
  have hT_injective : Function.Injective T := by
    intro p q hpq
    have hSub : T (p - q) = 0 := by
      calc
        T (p - q) = T p - T q := by simp [map_sub]
        _ = 0 := by rw [hpq]; simp
    have hpq' : p - q = 0 := hKerZero (p - q) hSub
    exact sub_eq_zero.mp hpq'
  obtain ⟨K, hK_pos, hAnti⟩ :=
    (LinearMap.injective_iff_antilipschitz T).mp hT_injective
  let η : ℝ := ((K : ℝ)⁻¹)
  have hη_pos : 0 < η := by
    -- The finite-dimensional injectivity constant converts to a positive lower-bound constant.
    dsimp [η]
    positivity
  have hLowerProd : ∀ p : Point, η * ‖p‖ ≤ ‖T p‖ := by
    intro p
    have hAntiNorm : ‖p‖ ≤ (K : ℝ) * ‖T p‖ := by
      simpa [dist_eq_norm, map_zero, T] using hAnti.le_mul_dist p 0
    have hK_real_pos : 0 < (K : ℝ) := by positivity
    have hScaled :
        (K : ℝ)⁻¹ * ‖p‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖T p‖) := by
      exact mul_le_mul_of_nonneg_left hAntiNorm (by positivity)
    have hDiv : (K : ℝ)⁻¹ * ‖p‖ ≤ ‖T p‖ := by
      calc
        (K : ℝ)⁻¹ * ‖p‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖T p‖) := hScaled
        _ = ‖T p‖ := by
          field_simp [hK_real_pos.ne', mul_assoc]
    simpa [η, mul_comm, mul_left_comm, mul_assoc] using hDiv
  refine ⟨η, hη_pos, ?_⟩
  intro p
  let pair : WithLp 2 (Reduced × Multiplier) :=
    WithLp.toLp 2 (((ZAt xStar).adjoint (WStar p), AStar.adjoint p))
  have hStackNorm :
      ‖T p‖ ≤
        ‖WithLp.toLp 2
            (((ZAt xStar).adjoint (WStar p), AStar.adjoint p))‖ := by
    -- Compare the product norm with the canonical `L²`-product norm componentwise.
    rw [Prod.norm_def]
    refine max_le_iff.mpr ?_
    constructor
    · have hFst : dist pair.fst 0 ≤ dist pair 0 := pair.dist_fst_le 0
      simpa [pair, T, AStar, WStar] using hFst
    · have hSnd : dist pair.snd 0 ≤ dist pair 0 := pair.dist_snd_le 0
      simpa [pair, T, AStar, WStar] using hSnd
  calc
    η * ‖p‖ ≤ ‖T p‖ := hLowerProd p
    _ ≤
        ‖WithLp.toLp 2
            (((ZAt xStar).adjoint
                (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar p)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p)‖ := by
          simpa [AStar, WStar] using hStackNorm

/-- Helper for Chapter12 Theorem 12.8.1: pointwise `C²` regularity of the constraints at
`xStar` already makes the Jacobian matrix field continuous at `xStar`. -/
lemma constraintGradientMatrix_continuousAtOfContDiffAt
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar) :
    ContinuousAt problem.constraintGradientMatrix xStar := by
  refine continuousAt_pi.2 fun row ↦ ?_
  refine continuousAt_pi.2 fun col ↦ ?_
  have hGradientContinuousAt :
      ContinuousAt (gradient (problem.constraint col)) xStar := by
    have hFderivContDiffAt :
        ContDiffAt ℝ 0 (fderiv ℝ (problem.constraint col)) xStar :=
      (hConstraintContDiffAt col).fderiv_right (by norm_num)
    have hGradientContDiffAt :
        ContDiffAt ℝ 0
          (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ (problem.constraint col))
          xStar := by
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp xStar
          hFderivContDiffAt
    change ContinuousAt
      (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ (problem.constraint col))
      xStar
    exact hGradientContDiffAt.continuousAt
  have hCoordinateContinuousAt :
      ContinuousAt (fun x : Point ↦ (gradient (problem.constraint col) x) row) xStar :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).continuousAt.comp
      hGradientContinuousAt
  simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply] using hCoordinateContinuousAt

/-- Helper for Chapter12 Theorem 12.8.1: the current reduced coordinate together with the
current Jacobian adjoint still controls the full point norm on a tail when only pointwise `C²`
regularity at `xStar` is assumed. -/
lemma iterateReducedConstraintPair_hasLowerBound_eventuallyAt
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (hx : Tendsto x atTop (nhds xStar))
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)) :
    ∃ κ > 0, ∀ᶠ k in atTop, ∀ p : Point,
      κ * ‖p‖ ≤
        ‖WithLp.toLp 2
            (((ZAt (x (k + 1))).adjoint p),
              (((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                p))‖ := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
      LinearMap.toContinuousLinearMap
  let A : Point → Multiplier →L[ℝ] Point := fun x ↦
    matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAcont : ContinuousAt A xStar := by
    exact hMatrixToCLMCont.continuousAt.comp
      (constraintGradientMatrix_continuousAtOfContDiffAt
        problem xStar hConstraintContDiffAt)
  have hxShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    refine Tendsto.congr' ?_ (hx.comp (Filter.tendsto_add_atTop_nat 1))
    exact Filter.Eventually.of_forall fun k ↦ rfl
  have hAstar : secondOrderCorrectionJacobianHasFullColumnRankAt A xStar := by
    intro y1 y2 hEq
    exact h_fullColumnRank hEq
  rcases eventually_uniform_jacobian_norm_lower_bound
      (fun k ↦ x (k + 1)) xStar A hxShift hAcont hAstar with
    ⟨γ, hγ_pos, K, hγ⟩
  let κ : ℝ := min 1 γ / 2
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    positivity
  refine ⟨κ, hκ_pos, ?_⟩
  filter_upwards [Filter.eventually_atTop.2 ⟨K, fun k hk ↦ hγ hk⟩] with k hk p
  let Ak : Multiplier →L[ℝ] Point := A (x (k + 1))
  let Ksub : Submodule ℝ Point := Ak.adjoint.ker
  let proj : Point := Ksub.starProjection p
  let orth : Point := p - proj
  let pair : WithLp 2 (Reduced × Multiplier) :=
    WithLp.toLp 2 (((ZAt (x (k + 1))).adjoint p), Ak.adjoint p)
  let pairNorm : ℝ :=
    ‖pair‖
  have hPairFst :
      ‖(ZAt (x (k + 1))).adjoint p‖ ≤ pairNorm := by
    have hFst : dist pair.fst 0 ≤ dist pair 0 := pair.dist_fst_le 0
    simpa [pair, pairNorm] using hFst
  have hPairSnd :
      ‖Ak.adjoint p‖ ≤ pairNorm := by
    have hSnd : dist pair.snd 0 ≤ dist pair 0 := pair.dist_snd_le 0
    simpa [pair, pairNorm] using hSnd
  have hOrthBound :
      γ * ‖orth‖ ≤ ‖Ak.adjoint p‖ := by
    -- The pointwise Chapter 12.6 orthogonal-component estimate controls the non-kernel part.
    simpa [Ak, A, matrixToCLM, Ksub, orth, proj] using
      adjointControls_kernelOrthogonalComponent Ak hγ_pos hk p
  have hProjNorm :
      ‖(ZAt (x (k + 1))).adjoint p‖ = ‖proj‖ := by
    -- Replace the reduced coordinate norm by the current kernel projection norm.
    simpa [Ak, A, matrixToCLM, Ksub, proj] using
      reducedNullMap_adjoint_norm_eq_starProjection_norm
        Ak
        (ZAt (x (k + 1)))
        ((h_stepDef (k + 1)).reducedNullMap)
        (hZAt_isometry (k + 1))
        p
  have hDecomp :
      p = proj + orth := by
    simp [orth, proj]
  have hNormSplit :
      ‖p‖ ≤ ‖proj‖ + ‖orth‖ := by
    calc
      ‖p‖ = ‖proj + orth‖ := by rw [hDecomp]
      _ ≤ ‖proj‖ + ‖orth‖ := norm_add_le _ _
  have hScaledProj :
      min 1 γ * ‖proj‖ ≤ ‖(ZAt (x (k + 1))).adjoint p‖ := by
    calc
      min 1 γ * ‖proj‖ ≤ 1 * ‖proj‖ := by
        gcongr
        exact min_le_left _ _
      _ = ‖proj‖ := by ring
      _ = ‖(ZAt (x (k + 1))).adjoint p‖ := by rw [hProjNorm]
  have hScaledOrth :
      min 1 γ * ‖orth‖ ≤ ‖Ak.adjoint p‖ := by
    calc
      min 1 γ * ‖orth‖ ≤ γ * ‖orth‖ := by
        gcongr
        exact min_le_right _ _
      _ ≤ ‖Ak.adjoint p‖ := hOrthBound
  have hSumBound :
      min 1 γ * (‖proj‖ + ‖orth‖) ≤
        ‖(ZAt (x (k + 1))).adjoint p‖ + ‖Ak.adjoint p‖ := by
    nlinarith [hScaledProj, hScaledOrth]
  have hAvgLeMax :
      (‖(ZAt (x (k + 1))).adjoint p‖ + ‖Ak.adjoint p‖) / 2 ≤
        max ‖(ZAt (x (k + 1))).adjoint p‖ ‖Ak.adjoint p‖ := by
    by_cases hcase :
        ‖(ZAt (x (k + 1))).adjoint p‖ ≤ ‖Ak.adjoint p‖
    · rw [max_eq_right hcase]
      linarith
    · have hcase' : ‖Ak.adjoint p‖ ≤ ‖(ZAt (x (k + 1))).adjoint p‖ := le_of_not_ge hcase
      rw [max_eq_left hcase']
      linarith
  have hMaxLePair :
      max ‖(ZAt (x (k + 1))).adjoint p‖ ‖Ak.adjoint p‖ ≤ pairNorm := by
    exact max_le hPairFst hPairSnd
  have hκ_nonneg : 0 ≤ κ := hκ_pos.le
  calc
    κ * ‖p‖ ≤ κ * (‖proj‖ + ‖orth‖) := by
      exact mul_le_mul_of_nonneg_left hNormSplit hκ_nonneg
    _ = (min 1 γ / 2) * (‖proj‖ + ‖orth‖) := by rfl
    _ ≤
        (‖(ZAt (x (k + 1))).adjoint p‖ + ‖Ak.adjoint p‖) / 2 := by
          nlinarith [hSumBound]
    _ ≤ max ‖(ZAt (x (k + 1))).adjoint p‖ ‖Ak.adjoint p‖ := hAvgLeMax
    _ ≤ pairNorm := hMaxLePair
    _ =
        ‖WithLp.toLp 2
            (((ZAt (x (k + 1))).adjoint p),
              (((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                p))‖ := by
          simp [pairNorm, pair, Ak, A, matrixToCLM]

/-- Helper for Chapter12 Theorem 12.8.1: the current reduced coordinate together with the
current Jacobian adjoint still controls the full point norm on a tail when the reduced-space
maps are given stagewise and only the pointwise `C²` data at `xStar` are available. -/
lemma iterateReducedConstraintPair_hasLowerBound_eventually_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (Z : ℕ → Reduced →L[ℝ] Point)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (Z k)
          (d k))
    (hZ_isometry : ∀ k : ℕ, Isometry (Z k))
    (hx : Tendsto x atTop (nhds xStar))
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)) :
    ∃ κ > 0, ∀ᶠ k in atTop, ∀ p : Point,
      κ * ‖p‖ ≤
        ‖WithLp.toLp 2
            (((Z (k + 1)).adjoint p),
              (((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                p))‖ := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
      LinearMap.toContinuousLinearMap
  let A : Point → Multiplier →L[ℝ] Point := fun x ↦
    matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAcont : ContinuousAt A xStar := by
    exact hMatrixToCLMCont.continuousAt.comp
      (constraintGradientMatrix_continuousAtOfContDiffAt
        problem xStar hConstraintContDiffAt)
  have hxShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    refine Tendsto.congr' ?_ (hx.comp (Filter.tendsto_add_atTop_nat 1))
    exact Filter.Eventually.of_forall fun k ↦ rfl
  have hAstar : secondOrderCorrectionJacobianHasFullColumnRankAt A xStar := by
    intro y1 y2 hEq
    exact h_fullColumnRank hEq
  rcases eventually_uniform_jacobian_norm_lower_bound
      (fun k ↦ x (k + 1)) xStar A hxShift hAcont hAstar with
    ⟨γ, hγ_pos, K, hγ⟩
  let κ : ℝ := min 1 γ / 2
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    positivity
  refine ⟨κ, hκ_pos, ?_⟩
  filter_upwards [Filter.eventually_atTop.2 ⟨K, fun k hk ↦ hγ hk⟩] with k hk p
  let Ak : Multiplier →L[ℝ] Point := A (x (k + 1))
  let Ksub : Submodule ℝ Point := Ak.adjoint.ker
  let proj : Point := Ksub.starProjection p
  let orth : Point := p - proj
  let pair : WithLp 2 (Reduced × Multiplier) :=
    WithLp.toLp 2 (((Z (k + 1)).adjoint p), Ak.adjoint p)
  let pairNorm : ℝ :=
    ‖pair‖
  have hPairFst :
      ‖(Z (k + 1)).adjoint p‖ ≤ pairNorm := by
    have hFst : dist pair.fst 0 ≤ dist pair 0 := pair.dist_fst_le 0
    simpa [pair, pairNorm] using hFst
  have hPairSnd :
      ‖Ak.adjoint p‖ ≤ pairNorm := by
    have hSnd : dist pair.snd 0 ≤ dist pair 0 := pair.dist_snd_le 0
    simpa [pair, pairNorm] using hSnd
  have hOrthBound :
      γ * ‖orth‖ ≤ ‖Ak.adjoint p‖ := by
    -- The current Jacobian adjoint controls the component orthogonal to its nullspace.
    simpa [Ak, A, matrixToCLM, Ksub, orth, proj] using
      adjointControls_kernelOrthogonalComponent Ak hγ_pos hk p
  have hProjNorm :
      ‖(Z (k + 1)).adjoint p‖ = ‖proj‖ := by
    -- Rewrite the reduced coordinate norm through the current kernel projection.
    simpa [Ak, A, matrixToCLM, Ksub, proj] using
      reducedNullMap_adjoint_norm_eq_starProjection_norm
        Ak
        (Z (k + 1))
        ((h_stepDef (k + 1)).reducedNullMap)
        (hZ_isometry (k + 1))
        p
  have hDecomp :
      p = proj + orth := by
    simp [orth, proj]
  have hNormSplit :
      ‖p‖ ≤ ‖proj‖ + ‖orth‖ := by
    calc
      ‖p‖ = ‖proj + orth‖ := by rw [hDecomp]
      _ ≤ ‖proj‖ + ‖orth‖ := norm_add_le _ _
  have hScaledProj :
      min 1 γ * ‖proj‖ ≤ ‖(Z (k + 1)).adjoint p‖ := by
    calc
      min 1 γ * ‖proj‖ ≤ 1 * ‖proj‖ := by
        gcongr
        exact min_le_left _ _
      _ = ‖proj‖ := by ring
      _ = ‖(Z (k + 1)).adjoint p‖ := by rw [hProjNorm]
  have hScaledOrth :
      min 1 γ * ‖orth‖ ≤ ‖Ak.adjoint p‖ := by
    calc
      min 1 γ * ‖orth‖ ≤ γ * ‖orth‖ := by
        gcongr
        exact min_le_right _ _
      _ ≤ ‖Ak.adjoint p‖ := hOrthBound
  have hSumBound :
      min 1 γ * (‖proj‖ + ‖orth‖) ≤
        ‖(Z (k + 1)).adjoint p‖ + ‖Ak.adjoint p‖ := by
    nlinarith [hScaledProj, hScaledOrth]
  have hAvgLeMax :
      (‖(Z (k + 1)).adjoint p‖ + ‖Ak.adjoint p‖) / 2 ≤
        max ‖(Z (k + 1)).adjoint p‖ ‖Ak.adjoint p‖ := by
    by_cases hcase :
        ‖(Z (k + 1)).adjoint p‖ ≤ ‖Ak.adjoint p‖
    · rw [max_eq_right hcase]
      linarith
    · have hcase' : ‖Ak.adjoint p‖ ≤ ‖(Z (k + 1)).adjoint p‖ := le_of_not_ge hcase
      rw [max_eq_left hcase']
      linarith
  have hMaxLePair :
      max ‖(Z (k + 1)).adjoint p‖ ‖Ak.adjoint p‖ ≤ pairNorm := by
    exact max_le hPairFst hPairSnd
  have hκ_nonneg : 0 ≤ κ := hκ_pos.le
  calc
    κ * ‖p‖ ≤ κ * (‖proj‖ + ‖orth‖) := by
      exact mul_le_mul_of_nonneg_left hNormSplit hκ_nonneg
    _ = (min 1 γ / 2) * (‖proj‖ + ‖orth‖) := by rfl
    _ ≤
        (‖(Z (k + 1)).adjoint p‖ + ‖Ak.adjoint p‖) / 2 := by
          nlinarith [hSumBound]
    _ ≤ max ‖(Z (k + 1)).adjoint p‖ ‖Ak.adjoint p‖ := hAvgLeMax
    _ ≤ pairNorm := hMaxLePair
    _ =
        ‖WithLp.toLp 2
            (((Z (k + 1)).adjoint p),
              (((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                p))‖ := by
          simp [pairNorm, pair, Ak, A, matrixToCLM]

/-- Helper for Chapter12 Theorem 12.8.1: pointwise `C²` regularity of the constraints at
`xStar` identifies the Fréchet derivative of the constraint vector with `A(xStar)ᵀ`. -/
lemma constraintVector_hasFDerivAt_constraintGradientAdjointAt
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar) :
    HasFDerivAt
      problem.constraintVector
      (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint)
      xStar := by
  let coordDeriv : Point →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) xStar
  have hCoord :
      HasFDerivAt (fun y : Point ↦ fun i : Fin m ↦ problem.constraint i y) coordDeriv xStar := by
    -- Differentiate the packaged coordinate family constraint-by-constraint at `xStar`.
    rw [hasFDerivAt_pi]
    intro i
    have hGrad :
        HasGradientAt (problem.constraint i) (gradient (problem.constraint i) xStar) xStar := by
      exact ((hConstraintContDiffAt i).differentiableAt (by norm_num)).hasGradientAt
    have hFDeriv :
        fderiv ℝ (problem.constraint i) xStar =
          InnerProductSpace.toDual ℝ Point (gradient (problem.constraint i) xStar) := by
      simpa using hGrad.hasFDerivAt.fderiv
    exact hGrad.hasFDerivAt.congr_fderiv hFDeriv.symm
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → Multiplier)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
        (fun i : Fin m ↦ problem.constraint i xStar) :=
    PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦ problem.constraint i xStar)
  have hComp :
      HasFDerivAt
        problem.constraintVector
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv)
        xStar := by
    -- Compose the coordinate derivative with the canonical `WithLp.toLp` packaging.
    change HasFDerivAt
      (((WithLp.toLp 2 : (Fin m → ℝ) → Multiplier) ∘ fun y : Point ↦ fun i : Fin m ↦
          problem.constraint i y))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        coordDeriv)
      xStar
    simpa [Function.comp] using hToLp.comp xStar hCoord
  have hDerivEq :
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv) =
        ContinuousLinearMap.adjoint
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap) := by
    -- Rewrite the packaged derivative coordinatewise using the pointwise adjoint-pairing bridge.
    ext p i
    calc
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
            coordDeriv) p) i
          = (fderiv ℝ (problem.constraint i) xStar) p := by
              simp [coordDeriv]
      _ = problem.toStandardPenaltyProblem.linearizedConstraintPairing xStar p i := by
            simpa [EqualityConstrainedProblem.toStandardPenaltyProblem] using
              (standardPenaltyLinearizedConstraintPairing_eq_fderiv_constraint
                problem.toStandardPenaltyProblem xStar p i).symm
      _ =
          (ContinuousLinearMap.adjoint
              ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
              p) i := by
                symm
                exact
                  constraintGradientAdjoint_apply_eq_linearizedConstraintPairingAt
                    problem xStar p hConstraintContDiffAt i
  exact hComp.congr_fderiv hDerivEq

/-- Helper for Chapter12 Theorem 12.8.1: feasibility at `xStar` and pointwise `C²`
regularity make the equality-constraint residual `c(x_k)` at most linear in the iterate error.
-/
lemma constraintVector_isBigO_iterateErrorAt
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (hx : Tendsto x atTop (nhds xStar)) :
    (fun k ↦ ‖problem.constraintVector (x k)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
  let c : Point → Multiplier := problem.constraintVector
  have hcDiffAt : DifferentiableAt ℝ c xStar := by
    exact
      (constraintVector_hasFDerivAt_constraintGradientAdjointAt
        problem xStar hConstraintContDiffAt).differentiableAt
  have hcAtStar : c xStar = 0 := by
    -- Feasibility of the KKT point identifies the limit constraint vector with `0`.
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
  have hcBigONhds :
      (fun y : Point ↦ c y - c xStar) =O[nhds xStar] fun y ↦ y - xStar :=
    hcDiffAt.isBigO_sub
  have hcBigOAtTop :
      (fun k ↦ c (x k)) =O[atTop] fun k ↦ x k - xStar := by
    -- Reindex the local first-order bound along the convergent iterate sequence.
    refine (hcBigONhds.comp_tendsto hx).congr' ?_ (EventuallyEq.refl _ _)
    exact Filter.Eventually.of_forall fun k ↦ by simp [hcAtStar]
  exact hcBigOAtTop.norm_left.norm_right

/-- Helper for Chapter12 Theorem 12.8.1: pointwise `C²` regularity at `xStar` already makes the
fixed-`λ*` Lagrangian gradient residual at most linear in the iterate error. -/
lemma lagrangianGradientResidual_isBigO_iterateErrorAt
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hObjectiveContDiffAt : ContDiffAt ℝ 2 problem.objective xStar)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (hx : Tendsto x atTop (nhds xStar)) :
    (fun k ↦
      ‖gradient problem.objective (x k) -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k)) lambdaStar‖) =O[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let lagrangianAt : Point → ℝ := fun y ↦ problem.lagrangian y lambdaStar
  have hConstraintSumContDiffAt :
      ContDiffAt ℝ 2 (fun y : Point ↦ ∑ i : Fin m, lambdaStar i * problem.constraint i y) xStar := by
    -- The fixed multiplier only scales and sums the locally `C²` constraints at `xStar`.
    refine ContDiffAt.sum ?_
    intro i _
    exact contDiffAt_const.mul (hConstraintContDiffAt i)
  have hLagrangianContDiffAt : ContDiffAt ℝ 2 lagrangianAt xStar := by
    -- The equality-constrained Lagrangian inherits the pointwise `C²` regularity at `xStar`.
    simpa [lagrangianAt, EqualityConstrainedProblem.lagrangian_eq] using
      hObjectiveContDiffAt.sub hConstraintSumContDiffAt
  have hGradientDiffAt : DifferentiableAt ℝ (gradient lagrangianAt) xStar := by
    have hFDerivContDiffAt :
        ContDiffAt ℝ 1 (fderiv ℝ lagrangianAt) xStar :=
      hLagrangianContDiffAt.fderiv_right (by norm_num)
    have hGradientContDiffAt :
        ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt) xStar := by
      -- Differentiate the gradient through `fderiv` and the Riesz isometry exactly once.
      exact
        (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
          xStar hFDerivContDiffAt
    change DifferentiableAt ℝ
      (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt) xStar
    exact hGradientContDiffAt.differentiableAt (by norm_num)
  have hStationary :
      gradient lagrangianAt xStar = 0 := by
    -- KKT stationarity collapses the base-point Lagrangian gradient to zero.
    simpa [lagrangianAt] using hKKT.stationarity
  have hGradientBigONhds :
      (fun y : Point ↦ gradient lagrangianAt y - gradient lagrangianAt xStar) =O[nhds xStar]
        fun y ↦ y - xStar :=
    hGradientDiffAt.isBigO_sub
  have hGradientBigOAtTop :
      (fun k ↦ gradient lagrangianAt (x k)) =O[atTop] fun k ↦ x k - xStar := by
    -- Reindex the local first-order bound along the convergent iterate sequence.
    refine (hGradientBigONhds.comp_tendsto hx).congr' ?_ (EventuallyEq.refl _ _)
    exact Filter.Eventually.of_forall fun k ↦ by simp [hStationary]
  have hObjectiveContDiffAtTop :
      ∀ᶠ k in atTop, ContDiffAt ℝ 2 problem.objective (x k) :=
    hx.eventually (hObjectiveContDiffAt.eventually (by simp))
  have hConstraintContDiffAtTop :
      ∀ᶠ k in atTop, ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) (x k) := by
    -- Because the constraint family is finite, the local `C²` neighborhood can be shared across
    -- all coordinates on a tail of the iterate sequence.
    exact Filter.eventually_all.2 fun i : Fin m ↦
      hx.eventually ((hConstraintContDiffAt i).eventually (by simp))
  have hRewrite :
      ∀ᶠ k in atTop,
        gradient lagrangianAt (x k) =
          gradient problem.objective (x k) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k)) lambdaStar := by
    filter_upwards [hObjectiveContDiffAtTop, hConstraintContDiffAtTop] with k hkObjective
        hkConstraint
    -- Route correction: use the local `ContDiffAt` rewrite on the eventual `x k` neighborhood
    -- rather than reopening any global `ContDiff` route.
    simpa [lagrangianAt] using
      gradient_lagrangian_eq_objective_sub_constraintGradientMatrixAt
        problem (x k) lambdaStar hkObjective hkConstraint
  exact (hGradientBigOAtTop.congr' hRewrite (EventuallyEq.refl _ _)).norm_left.norm_right

/-- Helper for Chapter12 Theorem 12.8.1: with only the pointwise `C²` data at `xStar`, the
reduced-Hessian step norm is still at most linear in the current iterate error. -/
lemma reducedHessianStep_norm_isBigO_iterateError_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (Z : ℕ → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hObjectiveContDiffAt : ContDiffAt ℝ 2 problem.objective xStar)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (Z k)
          (d k))
    (hZ_isometry : ∀ k : ℕ, Isometry (Z k))
    (hx : Tendsto x atTop (nhds xStar))
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap))
    (hB_invertible : ∀ k : ℕ, (B k).IsInvertible)
    (h_inverse_bounded : ∃ C > 0, ∀ k : ℕ, ‖(B k).inverse‖ ≤ C) :
    (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
  obtain ⟨κ, hκ_pos, hLowerNext⟩ :=
    iterateReducedConstraintPair_hasLowerBound_eventually_stagewiseLocal
      problem x d B Z xStar hConstraintContDiffAt h_stepDef hZ_isometry hx h_fullColumnRank
  have hLowerCurr :
      ∀ᶠ k in atTop, ∀ p : Point,
        κ * ‖p‖ ≤
          ‖WithLp.toLp 2
              (((Z k).adjoint p),
                (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x k))).toContinuousLinearMap).adjoint
                  p))‖ := by
    rw [Filter.eventually_atTop] at hLowerNext ⊢
    rcases hLowerNext with ⟨K, hK⟩
    refine ⟨K + 1, ?_⟩
    intro k hk p
    have hk' : K ≤ k - 1 := by omega
    have hkShift : k - 1 + 1 = k := by omega
    -- Reindex the stagewise coercive estimate from `k - 1` to the current index `k`.
    simpa [hkShift] using hK (k - 1) hk' p
  have hConstraintBigO :=
    constraintVector_isBigO_iterateErrorAt
      problem x xStar lambdaStar hConstraintContDiffAt hKKT hx
  have hGradientBigO :=
    lagrangianGradientResidual_isBigO_iterateErrorAt
      problem x xStar lambdaStar
      hObjectiveContDiffAt hConstraintContDiffAt hKKT hx
  obtain ⟨Cinv, hCinv_pos, hCinv⟩ := h_inverse_bounded
  rw [Asymptotics.isBigO_iff'] at hConstraintBigO hGradientBigO
  rcases hConstraintBigO with ⟨Cc, hCc_pos, hCc⟩
  rcases hGradientBigO with ⟨Cg, hCg_pos, hCg⟩
  refine Asymptotics.IsBigO.of_bound ((Cinv * Cg + Cc) / κ) ?_
  filter_upwards [hLowerCurr, hCc, hCg] with k hkLower hkConstraint hkGradient
  let Ak : Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
  let residual : Point :=
    gradient problem.objective (x k) -
      Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k)) lambdaStar
  let pairNorm : ℝ :=
    ‖WithLp.toLp 2 (((Z k).adjoint (d k)), Ak.adjoint (d k))‖
  have hConstraintCoord :
      ‖Ak.adjoint (d k)‖ ≤ Cc * ‖x k - xStar‖ := by
    -- The linearized constraint equation identifies the second stacked coordinate with
    -- `-c(x_k)`, and the local `=O` helper controls that residual by the iterate error.
    have hkConstraint' :
        ‖problem.constraintVector (x k)‖ ≤ Cc * ‖x k - xStar‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg hCc_pos.le (norm_nonneg _))] using hkConstraint
    simpa [Ak, (h_stepDef k).constraint_eq] using hkConstraint'
  have hReducedImageZero :
      (Z k).adjoint (Ak lambdaStar) = 0 := by
    -- The reduced-null map kills the current Jacobian image, so only the fixed-`λ*`
    -- Lagrangian residual remains in the reduced equation.
    apply ext_inner_left ℝ
    intro u
    calc
      inner ℝ u ((Z k).adjoint (Ak lambdaStar))
          = inner ℝ (Z k u) (Ak lambdaStar) := by
              simpa using
                (ContinuousLinearMap.adjoint_inner_right (Z k) u (Ak lambdaStar))
      _ = inner ℝ (Ak.adjoint (Z k u)) lambdaStar := by
            simpa using (ContinuousLinearMap.adjoint_inner_left Ak lambdaStar (Z k u)).symm
      _ = inner ℝ (0 : Multiplier) lambdaStar := by
            simp [Ak, (h_stepDef k).reducedNullMap.mem_ker u]
      _ = inner ℝ u 0 := by simp
  have hReducedResidual :
      ‖(Z k).adjoint (gradient problem.objective (x k))‖ ≤ ‖residual‖ := by
    let Ksub : Submodule ℝ Point := Ak.adjoint.ker
    have hRewrite :
        (Z k).adjoint (gradient problem.objective (x k)) =
          (Z k).adjoint residual := by
      -- Rewrite the reduced gradient through the fixed-`λ*` Lagrangian residual.
      rw [show gradient problem.objective (x k) = residual + Ak lambdaStar by
        simp [residual, Ak, sub_eq_add_neg, add_comm, add_left_comm]]
      simp [hReducedImageZero]
    calc
      ‖(Z k).adjoint (gradient problem.objective (x k))‖
          = ‖(Z k).adjoint residual‖ := by rw [hRewrite]
      _ = ‖Ksub.starProjection residual‖ := by
            simpa [Ak, Ksub] using
              reducedNullMap_adjoint_norm_eq_starProjection_norm
                Ak
                (Z k)
                (h_stepDef k).reducedNullMap
                (hZ_isometry k)
                residual
      _ ≤ ‖residual‖ := Ksub.norm_starProjection_apply_le residual
  have hReducedCoord :
      ‖(Z k).adjoint (d k)‖ ≤ (Cinv * Cg) * ‖x k - xStar‖ := by
    have hkGradient' :
        ‖residual‖ ≤ Cg * ‖x k - xStar‖ := by
      simpa [residual, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg hCg_pos.le (norm_nonneg _))] using hkGradient
    have hSolve :
        (Z k).adjoint (d k) =
          -((B k).inverse ((Z k).adjoint (gradient problem.objective (x k)))) := by
      -- Apply the inverse of `B_k` to the reduced equation and normalize the resulting solve.
      have hInvEq := congrArg (fun y ↦ (B k).inverse y) ((h_stepDef k).reduced_eq)
      simpa [(hB_invertible k).inverse_apply_self] using hInvEq
    calc
      ‖(Z k).adjoint (d k)‖
          = ‖(B k).inverse ((Z k).adjoint (gradient problem.objective (x k)))‖ := by
              simp [hSolve]
      _ ≤ ‖(B k).inverse‖ * ‖(Z k).adjoint (gradient problem.objective (x k))‖ := by
            exact (B k).inverse.le_opNorm _
      _ ≤ ‖(B k).inverse‖ * ‖residual‖ := by
            gcongr
      _ ≤ Cinv * ‖residual‖ := by
            gcongr
            exact hCinv k
      _ ≤ Cinv * (Cg * ‖x k - xStar‖) := by
            gcongr
      _ = (Cinv * Cg) * ‖x k - xStar‖ := by ring
  have hPairUpper :
      pairNorm ≤ ‖(Z k).adjoint (d k)‖ + ‖Ak.adjoint (d k)‖ := by
    -- Split the `WithLp` pair into its reduced and constraint components.
    have hPairDecomp :
        WithLp.toLp 2 (((Z k).adjoint (d k)), Ak.adjoint (d k)) =
          WithLp.toLp 2 (((Z k).adjoint (d k)), (0 : Multiplier)) +
            WithLp.toLp 2 ((0 : Reduced), Ak.adjoint (d k)) := by
      rw [← WithLp.toLp_add]
      simp
    calc
      pairNorm = ‖WithLp.toLp 2 (((Z k).adjoint (d k)), Ak.adjoint (d k))‖ := rfl
      _ =
          ‖WithLp.toLp 2 (((Z k).adjoint (d k)), (0 : Multiplier)) +
              WithLp.toLp 2 ((0 : Reduced), Ak.adjoint (d k))‖ := by
                rw [hPairDecomp]
      _ ≤ ‖WithLp.toLp 2 (((Z k).adjoint (d k)), (0 : Multiplier))‖ +
            ‖WithLp.toLp 2 ((0 : Reduced), Ak.adjoint (d k))‖ := norm_add_le _ _
      _ = ‖(Z k).adjoint (d k)‖ + ‖Ak.adjoint (d k)‖ := by
            rw [WithLp.norm_toLp_fst 2 Reduced Multiplier, WithLp.norm_toLp_snd 2 Reduced Multiplier]
  have hTotal :
      κ * ‖d k‖ ≤ (Cinv * Cg + Cc) * ‖x k - xStar‖ := by
    calc
      κ * ‖d k‖ ≤ pairNorm := hkLower (d k)
      _ ≤ ‖(Z k).adjoint (d k)‖ + ‖Ak.adjoint (d k)‖ := hPairUpper
      _ ≤ (Cinv * Cg) * ‖x k - xStar‖ + Cc * ‖x k - xStar‖ := by
            gcongr
      _ = (Cinv * Cg + Cc) * ‖x k - xStar‖ := by ring
  have hFinal : ‖d k‖ ≤ ((Cinv * Cg + Cc) / κ) * ‖x k - xStar‖ := by
    rw [show ((Cinv * Cg + Cc) / κ) * ‖x k - xStar‖ =
        ((Cinv * Cg + Cc) * ‖x k - xStar‖) / κ by field_simp [hκ_pos.ne']]
    have hTotal' : ‖d k‖ * κ ≤ (Cinv * Cg + Cc) * ‖x k - xStar‖ := by
      simpa [mul_comm] using hTotal
    exact (le_div_iff₀ hκ_pos).2 hTotal'
  have hBoundNonneg : 0 ≤ ((Cinv * Cg + Cc) / κ) * ‖x k - xStar‖ := by
    positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hBoundNonneg] using hFinal

/-- Helper for Chapter12 Theorem 12.8.1: pointwise `C²` regularity at `xStar` identifies the
Fréchet derivative of the fixed-`λ*` Lagrangian gradient with `W(xStar, λ*)`. -/
lemma lagrangianGradient_hasFDerivAt_lagrangianHessianAtAt
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hObjectiveContDiffAt : ContDiffAt ℝ 2 problem.objective xStar)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar) :
    HasFDerivAt
      (gradient (fun y : Point ↦ problem.lagrangian y lambdaStar))
      (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar)
      xStar := by
  let lagrangianAt : Point → ℝ := fun y ↦ problem.lagrangian y lambdaStar
  have hConstraintSumContDiffAt :
      ContDiffAt ℝ 2 (fun y : Point ↦ ∑ i : Fin m, lambdaStar i * problem.constraint i y) xStar := by
    -- The fixed multiplier only scales and sums the locally `C²` constraints at `xStar`.
    refine ContDiffAt.sum ?_
    intro i _
    exact contDiffAt_const.mul (hConstraintContDiffAt i)
  have hLagrangianContDiffAt : ContDiffAt ℝ 2 lagrangianAt xStar := by
    -- The equality-constrained Lagrangian is locally `C²` at `xStar`.
    simpa [lagrangianAt, EqualityConstrainedProblem.lagrangian_eq] using
      hObjectiveContDiffAt.sub hConstraintSumContDiffAt
  have hGradientDiffAt : DifferentiableAt ℝ (gradient lagrangianAt) xStar := by
    have hFDerivContDiffAt :
        ContDiffAt ℝ 1 (fderiv ℝ lagrangianAt) xStar :=
      hLagrangianContDiffAt.fderiv_right (by norm_num)
    have hGradientContDiffAt :
        ContDiffAt ℝ 1
          (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt) xStar := by
      -- Differentiate the gradient through `fderiv` and then transport it back with the Riesz
      -- isometry.
      exact
        (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
          xStar hFDerivContDiffAt
    change DifferentiableAt ℝ
      (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt) xStar
    exact hGradientContDiffAt.differentiableAt (by norm_num)
  have hFDeriv :
      HasFDerivAt
        (gradient lagrangianAt)
        (fderiv ℝ (gradient lagrangianAt) xStar)
        xStar :=
    -- Normalize the derivative spelling to `fderiv` before comparing with `W(xStar, λ*)`.
    hGradientDiffAt.hasFDerivAt
  have hTarget :
      problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar =
        fderiv ℝ (gradient lagrangianAt) xStar := by
    -- The Chapter 12 Hessian owner is exactly the Fréchet derivative of the fixed-`λ*`
    -- Lagrangian gradient at `xStar`.
    ext d i
    change ((problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar) d) i =
      ((fderiv ℝ
          (gradient fun y : Point ↦ problem.toStandardPenaltyProblem.lagrangian y lambdaStar)
          xStar) d) i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) <|
      by
        simpa [lagrangianAt, StandardPenaltyProblem.lagrangian_eq,
          EqualityConstrainedProblem.lagrangian_eq] using
          (StandardPenaltyProblem.lagrangianHessianAt_apply
            problem.toStandardPenaltyProblem xStar lambdaStar d)
  exact hFDeriv.congr_fderiv hTarget.symm

/-- Helper for Chapter12 Theorem 12.8.1: with only pointwise `C²` data at `xStar`, the shifted
fixed-`λ*` Lagrangian gradient remainder is little-`o` of the current iterate error. -/
lemma shiftedLagrangianGradientResidual_isLittleO_iterateError_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hObjectiveContDiffAt : ContDiffAt ℝ 2 problem.objective xStar)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖gradient problem.objective (x (k + 1)) -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
          problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
            (x (k + 1) - xStar)‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let lagrangianAt : Point → ℝ := fun y ↦ problem.lagrangian y lambdaStar
  have hGradientDeriv :
      HasFDerivAt
        (gradient lagrangianAt)
        (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar)
        xStar :=
    lagrangianGradient_hasFDerivAt_lagrangianHessianAtAt
      problem xStar lambdaStar hObjectiveContDiffAt hConstraintContDiffAt
  have hStationary :
      gradient lagrangianAt xStar = 0 := by
    -- KKT stationarity says that the fixed-`λ*` Lagrangian gradient vanishes at `xStar`.
    simpa [lagrangianAt] using hKKT.stationarity
  have hShift :
      Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate sequence once before composing the local remainder.
    exact hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO x d xStar h_update hStepBigO
  have hRemainderNhds :
      (fun y : Point ↦
        gradient lagrangianAt y - gradient lagrangianAt xStar -
          problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar (y - xStar)) =o[
            nhds xStar] fun y : Point ↦ y - xStar := by
    -- Use the Fréchet derivative remainder once at `xStar` and keep the Hessian in the owner
    -- spelling from this file.
    simpa [lagrangianAt] using hGradientDeriv.isLittleO
  have hRemainderAtTop :
      (fun k ↦
        gradient lagrangianAt (x (k + 1)) - gradient lagrangianAt xStar -
          problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
            (x (k + 1) - xStar)) =o[atTop]
        fun k ↦ x (k + 1) - xStar := by
    -- Reindex the local remainder along the shifted iterate tail.
    refine (hRemainderNhds.comp_tendsto hShift).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hObjectiveContDiffAtTop :
      ∀ᶠ k in atTop, ContDiffAt ℝ 2 problem.objective (x (k + 1)) :=
    hShift.eventually (hObjectiveContDiffAt.eventually (by simp))
  have hConstraintContDiffAtTop :
      ∀ᶠ k in atTop, ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) (x (k + 1)) := by
    -- The finite constraint family shares one local `C²` neighborhood along the shifted tail.
    exact Filter.eventually_all.2 fun i : Fin m ↦
      hShift.eventually ((hConstraintContDiffAt i).eventually (by simp))
  have hRewrite :
      ∀ᶠ k in atTop,
        gradient lagrangianAt (x (k + 1)) - gradient lagrangianAt xStar -
            problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
              (x (k + 1) - xStar) =
          gradient problem.objective (x (k + 1)) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
            problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
              (x (k + 1) - xStar) := by
    filter_upwards [hObjectiveContDiffAtTop, hConstraintContDiffAtTop] with k hkObjective
        hkConstraint
    -- Route correction: rewrite only the local fixed-`λ*` Lagrangian gradient term on the
    -- shifted eventual neighborhood coming from `ContDiffAt`.
    rw [hStationary]
    simpa [lagrangianAt] using
      gradient_lagrangian_eq_objective_sub_constraintGradientMatrixAt
        problem (x (k + 1)) lambdaStar hkObjective hkConstraint
  exact
    ((hRemainderAtTop.congr' hRewrite (EventuallyEq.refl _ _)).norm_left.norm_right).trans_isBigO
      hIterateBigO

/-- Helper for Chapter12 Theorem 12.8.1: pointwise `C²` regularity at `xStar` already makes the
bundled adjoint Jacobian field continuous there in the owner spelling used later. -/
lemma constraintGradientAdjointField_continuousAtOfContDiffAt
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar) :
    ContinuousAt
      (fun y : Point ↦
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix y)).toContinuousLinearMap).adjoint)
      xStar := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
      LinearMap.toContinuousLinearMap
  let A : Point → Multiplier →L[ℝ] Point := fun y ↦
    matrixToCLM (problem.constraintGradientMatrix y)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAcont : ContinuousAt A xStar := by
    -- Repackage matrix continuity as continuity of the Jacobian viewed as a continuous linear
    -- map so the adjoint continuity can be applied once.
    exact
      hMatrixToCLMCont.continuousAt.comp
        (constraintGradientMatrix_continuousAtOfContDiffAt
          problem xStar hConstraintContDiffAt)
  show ContinuousAt ((fun T : Multiplier →L[ℝ] Point ↦ T.adjoint) ∘ A) xStar
  simpa [A, matrixToCLM, Function.comp] using
    ((ContinuousLinearMap.adjoint.continuous).continuousAt.comp hAcont)

/-- Helper for Chapter12 Theorem 12.8.1: near `xStar`, the constraint-vector linearization error
at a current base point is uniformly small relative to the step norm. This is the moving-base
Taylor remainder needed to convert the exact step equation `A(x_k)ᵀ d_k = -c(x_k)` into the
next-constraint estimate `c(x_(k+1)) = o(‖d_k‖)`. -/
lemma constraintVectorLinearizationError_le_eps_mul_step_nearCluster
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x ∈ Metric.closedBall xStar (ρ / 2), ∀ d, ‖d‖ ≤ ρ / 2 →
      ‖problem.constraintVector (x + d) - problem.constraintVector x -
          (((Matrix.toEuclideanLin
                (problem.constraintGradientMatrix x)).toContinuousLinearMap).adjoint d)‖ ≤
        ε * ‖d‖ := by
  let c : Point → Multiplier := problem.constraintVector
  let AAdj : Point → Point →L[ℝ] Multiplier := fun y ↦
    ((Matrix.toEuclideanLin (problem.constraintGradientMatrix y)).toContinuousLinearMap).adjoint
  have hAAdjCont : ContinuousAt AAdj xStar := by
    -- Package continuity of the current Jacobian adjoint field once at `xStar`.
    simpa [AAdj] using
      constraintGradientAdjointField_continuousAtOfContDiffAt
        problem xStar hConstraintContDiffAt
  have hConstraintEventually :
      ∀ᶠ z in nhds xStar, ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) z := by
    -- Because the constraint family is finite, the pointwise `C²` neighborhoods can be shared
    -- across all coordinates on one ball around `xStar`.
    exact Filter.eventually_all.2 fun i : Fin m ↦
      (hConstraintContDiffAt i).eventually (by simp)
  rcases Metric.mem_nhds_iff.mp hConstraintEventually with ⟨r0, hr0_pos, hr0⟩
  rw [Metric.continuousAt_iff'] at hAAdjCont
  rcases Metric.eventually_nhds_iff.1 (hAAdjCont (ε / 2) (half_pos hε)) with ⟨s, hs_pos, hs⟩
  let ρ : ℝ := min r0 s / 2
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    positivity
  refine ⟨ρ, hρ_pos, ?_⟩
  intro x hx d hd
  have hx_norm : dist x xStar ≤ ρ / 2 := by
    simpa [Metric.mem_closedBall] using hx
  have hx_small : dist x xStar ≤ min r0 s / 4 := by
    dsimp [ρ] at hx_norm
    nlinarith
  have hd_small : ‖d‖ ≤ min r0 s / 4 := by
    dsimp [ρ] at hd
    nlinarith
  have hhalf_lt_r0 : min r0 s / 2 < r0 := by
    have hmin_pos : 0 < min r0 s := lt_min hr0_pos hs_pos
    nlinarith [min_le_left r0 s, hmin_pos]
  have hhalf_lt_s : min r0 s / 2 < s := by
    have hmin_pos : 0 < min r0 s := lt_min hr0_pos hs_pos
    nlinarith [min_le_right r0 s, hmin_pos]
  have hx_lt_r0 : dist x xStar < r0 := by
    calc
      dist x xStar ≤ min r0 s / 4 := hx_small
      _ < r0 := by
            have hmin_pos : 0 < min r0 s := lt_min hr0_pos hs_pos
            nlinarith [min_le_left r0 s, hmin_pos]
  have hx_lt_s : dist x xStar < s := by
    calc
      dist x xStar ≤ min r0 s / 4 := hx_small
      _ < s := by
            have hmin_pos : 0 < min r0 s := lt_min hr0_pos hs_pos
            nlinarith [min_le_right r0 s, hmin_pos]
  have hxC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x := by
    intro i
    exact hr0 (by simpa [Metric.mem_ball] using hx_lt_r0) i
  have hHasFDerivWithin :
      ∀ z ∈ Metric.closedBall x ‖d‖,
        HasFDerivWithinAt c (AAdj z) (Metric.closedBall x ‖d‖) z := by
    intro z hz
    have hz_norm : dist z x ≤ ‖d‖ := by
      simpa [Metric.mem_closedBall] using hz
    have hz_lt_r0 : dist z xStar < r0 := by
      calc
        dist z xStar ≤ dist z x + dist x xStar := dist_triangle _ _ _
        _ ≤ ‖d‖ + dist x xStar := by gcongr
        _ ≤ min r0 s / 4 + min r0 s / 4 := by
              linarith
        _ = min r0 s / 2 := by ring
        _ < r0 := hhalf_lt_r0
    have hz_lt_s : dist z xStar < s := by
      calc
        dist z xStar ≤ dist z x + dist x xStar := dist_triangle _ _ _
        _ ≤ ‖d‖ + dist x xStar := by gcongr
        _ ≤ min r0 s / 4 + min r0 s / 4 := by
              linarith
        _ = min r0 s / 2 := by ring
        _ < s := hhalf_lt_s
    have hzC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) z := by
      intro i
      exact hr0 (by simpa [Metric.mem_ball] using hz_lt_r0) i
    exact
      (constraintVector_hasFDerivAt_constraintGradientAdjointAt problem z hzC2).hasFDerivWithinAt
  have hbound :
      ∀ z ∈ Metric.closedBall x ‖d‖, ‖AAdj z - AAdj x‖ ≤ ε := by
    intro z hz
    have hz_norm : dist z x ≤ ‖d‖ := by
      simpa [Metric.mem_closedBall] using hz
    have hz_lt_s : dist z xStar < s := by
      calc
        dist z xStar ≤ dist z x + dist x xStar := dist_triangle _ _ _
        _ ≤ ‖d‖ + dist x xStar := by gcongr
        _ ≤ min r0 s / 4 + min r0 s / 4 := by
              linarith
        _ = min r0 s / 2 := by ring
        _ < s := hhalf_lt_s
    have hzAdj :
        ‖AAdj z - AAdj xStar‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, AAdj] using hs hz_lt_s
    have hxAdj :
        ‖AAdj xStar - AAdj x‖ < ε / 2 := by
      have hxAdj' : ‖AAdj x - AAdj xStar‖ < ε / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm, AAdj] using hs hx_lt_s
      rw [norm_sub_rev]
      exact hxAdj'
    have hsum :
        ‖AAdj z - AAdj xStar‖ + ‖AAdj xStar - AAdj x‖ < ε := by
      have hsum' := add_lt_add hzAdj hxAdj
      nlinarith
    have hsplit :
        AAdj z - AAdj x = (AAdj z - AAdj xStar) + (AAdj xStar - AAdj x) := by
      abel_nf
    calc
      ‖AAdj z - AAdj x‖ = ‖(AAdj z - AAdj xStar) + (AAdj xStar - AAdj x)‖ := by
        rw [hsplit]
      _ ≤ ‖AAdj z - AAdj xStar‖ + ‖AAdj xStar - AAdj x‖ := norm_add_le _ _
      _ ≤ ε := le_of_lt hsum
  have hx_mem : x ∈ Metric.closedBall x ‖d‖ := by
    simp [Metric.mem_closedBall]
  have hxd_mem : x + d ∈ Metric.closedBall x ‖d‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [sub_eq_add_neg, add_assoc]
  have hMeanValue :=
    (convex_closedBall x ‖d‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := c)
      (f' := AAdj)
      (x := x)
      (y := x + d)
      (φ := AAdj x)
      hHasFDerivWithin
      hbound
      hx_mem
      hxd_mem
  simpa [c, AAdj, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hMeanValue

/-- Helper for Chapter12 Theorem 12.8.1: the exact step equation cancels the current linearized
constraint term, so the next constraint residual `c(x_(k+1))` is little-`o` of the current
iterate error. -/
lemma constraintVectorNext_isLittleO_iterateError_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦ ‖problem.constraintVector (x (k + 1))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  rw [Asymptotics.isBigO_iff'] at hStepBigO
  rcases hStepBigO with ⟨C, hC_pos, hStepBound⟩
  have hErrTendsto :
      Tendsto (fun k ↦ ‖x k - xStar‖) atTop (nhds (0 : ℝ)) := by
    simpa using
      (hx.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ xStar) atTop (nhds xStar))).norm
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    constraintVectorLinearizationError_le_eps_mul_step_nearCluster
      problem xStar hConstraintContDiffAt (show 0 < c / C by positivity)
  have hxBall :
      ∀ᶠ k in atTop, x k ∈ Metric.closedBall xStar (ρ / 2) := by
    have hErrSmall :
        ∀ᶠ k in atTop, ‖x k - xStar‖ < ρ / 2 := by
      exact hErrTendsto.eventually (Iio_mem_nhds (half_pos hρ_pos))
    filter_upwards [hErrSmall] with k hk
    simpa [Metric.mem_closedBall, dist_eq_norm] using le_of_lt hk
  have hStepSmall :
      ∀ᶠ k in atTop, ‖d k‖ ≤ ρ / 2 := by
    have hScaledTendsto :
        Tendsto (fun k ↦ C * ‖x k - xStar‖) atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_const_nhds.mul hErrTendsto)
    have hScaledSmall :
        ∀ᶠ k in atTop, C * ‖x k - xStar‖ < ρ / 2 := by
      exact hScaledTendsto.eventually (Iio_mem_nhds (half_pos hρ_pos))
    filter_upwards [hStepBound, hScaledSmall] with k hkBound hkSmall
    have hkBound' : ‖d k‖ ≤ C * ‖x k - xStar‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg hC_pos.le (norm_nonneg _))] using hkBound
    exact le_trans hkBound' (le_of_lt hkSmall)
  filter_upwards [hxBall, hStepSmall, hStepBound] with k hkx hkd hkBound
  have hkLinear :
      ‖problem.constraintVector (x k + d k) - problem.constraintVector (x k) -
          (((Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (x k))).toContinuousLinearMap).adjoint
            (d k))‖ ≤
        (c / C) * ‖d k‖ :=
    hρ (x k) hkx (d k) hkd
  have hkRewrite :
      problem.constraintVector (x k + d k) - problem.constraintVector (x k) -
          (((Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (x k))).toContinuousLinearMap).adjoint
            (d k)) =
        problem.constraintVector (x (k + 1)) := by
    -- Route correction: use the exact current step equation to cancel the linearized constraint
    -- term before normalizing the bound to `c(x_(k+1))`.
    rw [(h_stepDef k).constraint_eq, h_update k]
    abel
  have hkConstraint :
      ‖problem.constraintVector (x (k + 1))‖ ≤ (c / C) * ‖d k‖ := by
    simpa [hkRewrite] using hkLinear
  have hkFinal :
      ‖problem.constraintVector (x (k + 1))‖ ≤ c * ‖x k - xStar‖ := by
    have hkBound' : ‖d k‖ ≤ C * ‖x k - xStar‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg hC_pos.le (norm_nonneg _))] using hkBound
    have hScale :
        (c / C) * ‖d k‖ ≤ c * ‖x k - xStar‖ := by
      have hdiv_nonneg : 0 ≤ c / C := by positivity
      calc
        (c / C) * ‖d k‖ ≤ (c / C) * (C * ‖x k - xStar‖) := by
          exact mul_le_mul_of_nonneg_left hkBound' hdiv_nonneg
        _ = c * ‖x k - xStar‖ := by
              field_simp [hC_pos.ne']
    exact hkConstraint.trans hScale
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hkFinal

/-- Helper for Chapter12 Theorem 12.8.1: with only pointwise `C²` data at `xStar`, the
current-vs-star adjoint Jacobian perturbation applied to the small step `d_(k+1)` is
little-`o` of the current iterate error. -/
lemma constraintGradientAdjointPerturbation_apply_isLittleO_iterateErrorAt
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖((((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint -
              ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint)
            (d (k + 1)))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
      LinearMap.toContinuousLinearMap
  let A : Point → Multiplier →L[ℝ] Point := fun y ↦
    matrixToCLM (problem.constraintGradientMatrix y)
  have hShift :
      Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate sequence once so the perturbation acts on the same stage as
    -- the reduced-Hessian step equation.
    exact hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO x d xStar h_update hStepBigO
  have hShiftStepBigO :
      (fun k ↦ ‖d (k + 1)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- Shift the step bound and then normalize the denominator back to the current iterate error.
    exact
      (hStepBigO.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).trans hIterateBigO
  have hAdjCont :
      ContinuousAt (fun y : Point ↦ (A y).adjoint) xStar := by
    simpa [A, matrixToCLM] using
      constraintGradientAdjointField_continuousAtOfContDiffAt
        problem xStar hConstraintContDiffAt
  have hOpTendstoZero :
      Tendsto (fun y : Point ↦ ‖(A xStar).adjoint - (A y).adjoint‖) (nhds xStar) (nhds (0 : ℝ)) := by
    have hSubCont :
        ContinuousAt (fun y : Point ↦ (A xStar).adjoint - (A y).adjoint) xStar :=
      continuousAt_const.sub hAdjCont
    simpa using hSubCont.norm.tendsto
  have hOpLittleO :
      (fun y : Point ↦ ‖(A xStar).adjoint - (A y).adjoint‖) =o[nhds xStar]
        (fun _ : Point ↦ (1 : ℝ)) := by
    -- A continuous operator field has vanishing operator-norm difference against the constant
    -- function `1`.
    exact (isLittleO_one_iff ℝ).2 hOpTendstoZero
  have hOpAtTop :
      (fun k ↦ ‖(A xStar).adjoint - (A (x (k + 1))).adjoint‖) =o[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
    -- Reindex the operator-norm perturbation along the shifted iterate tail.
    refine (hOpLittleO.comp_tendsto hShift).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hProduct :
      (fun k ↦ ‖(A xStar).adjoint - (A (x (k + 1))).adjoint‖ * ‖d (k + 1)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    by simpa using hOpAtTop.mul_isBigO hShiftStepBigO
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hProduct.bound hc] with k hk
  have hApplyBound :
      ‖((A xStar).adjoint - (A (x (k + 1))).adjoint) (d (k + 1))‖ ≤
        ‖(A xStar).adjoint - (A (x (k + 1))).adjoint‖ * ‖d (k + 1)‖ := by
    exact ((A xStar).adjoint - (A (x (k + 1))).adjoint).le_opNorm (d (k + 1))
  have hk' :
      ‖(A xStar).adjoint - (A (x (k + 1))).adjoint‖ * ‖d (k + 1)‖ ≤
        c * ‖x k - xStar‖ := by
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  simpa [A, matrixToCLM, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hApplyBound.trans hk'

/-- Helper for Chapter12 Theorem 12.8.1: with only pointwise `C²` data at `xStar`, the shifted
constraint-vector Taylor remainder is little-`o` of the current iterate error. -/
lemma constraintVectorResidual_linearization_isLittleO_iterateErrorAt
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            (x (k + 1) - xStar)) -
          problem.constraintVector (x (k + 1))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  have hConstraintDeriv :
      HasFDerivAt
        problem.constraintVector
        (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint)
        xStar :=
    constraintVector_hasFDerivAt_constraintGradientAdjointAt
      problem xStar hConstraintContDiffAt
  have hFeasible :
      problem.constraintVector xStar = 0 := by
    -- Feasibility of the KKT point collapses the base constraint vector to zero.
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
  have hShift :
      Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate sequence once before composing the local Taylor remainder.
    exact hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO x d xStar h_update hStepBigO
  have hRemainderNhds :
      (fun y : Point ↦
        problem.constraintVector y -
          (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            (y - xStar))) =o[nhds xStar]
        fun y : Point ↦ y - xStar := by
    -- Use the Fréchet derivative remainder once and simplify the base constraint value with
    -- feasibility at `xStar`.
    simpa [hFeasible] using hConstraintDeriv.isLittleO
  have hRemainderAtTop :
      (fun k ↦
        problem.constraintVector (x (k + 1)) -
          (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            (x (k + 1) - xStar))) =o[atTop]
        fun k ↦ x (k + 1) - xStar := by
    -- Reindex the local remainder along the shifted iterate tail.
    refine (hRemainderNhds.comp_tendsto hShift).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hSwap :
      ∀ k : ℕ,
        ‖problem.constraintVector (x (k + 1)) -
            (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
              (x (k + 1) - xStar))‖ =
          ‖(((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
                (x (k + 1) - xStar)) -
              problem.constraintVector (x (k + 1))‖ := by
    intro k
    -- Rewrite the final norm through the negated remainder so the helper matches the source
    -- spelling `A(x*)ᵀ e_(k+1) - c_(k+1)`.
    calc
      ‖problem.constraintVector (x (k + 1)) -
          (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
            (x (k + 1) - xStar))‖
          =
            ‖-((((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
                (x (k + 1) - xStar)) -
              problem.constraintVector (x (k + 1)))‖ := by
              congr 1
              abel
      _ =
          ‖(((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
                (x (k + 1) - xStar)) -
              problem.constraintVector (x (k + 1))‖ := by
              rw [norm_neg]
  exact
    ((hRemainderAtTop.norm_left.norm_right).congr hSwap (fun _ ↦ rfl)).trans_isBigO
      hIterateBigO

/-- Helper for Chapter12 Theorem 12.8.1: with only pointwise `C²` data at `xStar`, the fixed
constraint-coordinate part of the next-step error already satisfies the source estimate
`(12.8.32)`-`(12.8.33)` in little-`o` form. -/
lemma constraintJacobianAdjoint_nextError_isLittleO_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (Z : ℕ → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (Z k)
          (d k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
          (x (k + 2) - xStar)‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let AStarAdj : Point →L[ℝ] Multiplier :=
    ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
  have hConstraintResidual :
      (fun k ↦
        ‖AStarAdj (x (k + 1) - xStar) - problem.constraintVector (x (k + 1))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    constraintVectorResidual_linearization_isLittleO_iterateErrorAt
      problem x d xStar lambdaStar
      hConstraintContDiffAt hKKT h_update hx hStepBigO
  have hPerturbation :
      (fun k ↦
        ‖((AStarAdj -
                ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint)
              (d (k + 1)) )‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    constraintGradientAdjointPerturbation_apply_isLittleO_iterateErrorAt
      problem x d xStar hConstraintContDiffAt h_update hx hStepBigO
  let sumBound : ℕ → ℝ := fun k ↦
    ‖AStarAdj (x (k + 1) - xStar) - problem.constraintVector (x (k + 1))‖ +
      ‖((AStarAdj -
            ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint)
          (d (k + 1)) )‖
  have hSum :
      sumBound =o[atTop] fun k ↦ ‖x k - xStar‖ :=
    hConstraintResidual.add hPerturbation
  have hTargetBigO :
      (fun k ↦
        ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar)‖) =O[atTop]
        sumBound := by
    refine Asymptotics.IsBigO.of_bound' <| Filter.Eventually.of_forall ?_
    intro k
    let AkAdj : Point →L[ℝ] Multiplier :=
      ((Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
    have hConstraintEq :
        problem.constraintVector (x (k + 1)) = -(AkAdj (d (k + 1))) := by
      -- The step definition cancels the current Jacobian term exactly.
      simpa [AkAdj] using (congrArg Neg.neg ((h_stepDef (k + 1)).constraint_eq)).symm
    have hAdjointEq :
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint = AStarAdj := by
      -- Normalize the linear adjoint to the continuous-linear-map adjoint once.
      simpa [AStarAdj] using
        (LinearMap.adjoint_eq_toCLM_adjoint
          (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)))
    have hAdjointPoint :
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar) =
          AStarAdj (x (k + 2) - xStar) := by
      -- Evaluate the normalized adjoint equality on the concrete next-step error.
      exact congrArg (fun f : Point →ₗ[ℝ] Multiplier ↦ f (x (k + 2) - xStar)) hAdjointEq
    have hDecomp :
        AStarAdj (x (k + 2) - xStar) =
          (AStarAdj (x (k + 1) - xStar) - problem.constraintVector (x (k + 1))) +
            ((AStarAdj - AkAdj) (d (k + 1))) := by
      -- Route correction: use the exact source decomposition
      -- `A(x*)ᵀ e_(k+2) = (A(x*)ᵀ e_(k+1) - c_(k+1)) + (A(x*)ᵀ - A_(k+1)ᵀ) d_(k+1)`.
      calc
        AStarAdj (x (k + 2) - xStar)
            = AStarAdj ((x (k + 1) - xStar) + d (k + 1)) := by
                rw [h_update (k + 1)]
                abel
        _ = AStarAdj (x (k + 1) - xStar) + AStarAdj (d (k + 1)) := by
              simp
        _ = (AStarAdj (x (k + 1) - xStar) - problem.constraintVector (x (k + 1))) +
              (AStarAdj (d (k + 1)) + problem.constraintVector (x (k + 1))) := by
                abel
        _ = (AStarAdj (x (k + 1) - xStar) - problem.constraintVector (x (k + 1))) +
              (AStarAdj (d (k + 1)) - AkAdj (d (k + 1))) := by
                rw [hConstraintEq]
                abel
        _ = (AStarAdj (x (k + 1) - xStar) - problem.constraintVector (x (k + 1))) +
              ((AStarAdj - AkAdj) (d (k + 1))) := by
                simp [sub_eq_add_neg]
    have hPoint :
        ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar)‖ ≤
          sumBound k := by
      calc
        ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
              (x (k + 2) - xStar)‖
            = ‖AStarAdj (x (k + 2) - xStar)‖ := by rw [hAdjointPoint]
        _ =
            ‖(AStarAdj (x (k + 1) - xStar) - problem.constraintVector (x (k + 1))) +
                ((AStarAdj - AkAdj) (d (k + 1)) )‖ := by rw [hDecomp]
        _ ≤
            ‖AStarAdj (x (k + 1) - xStar) - problem.constraintVector (x (k + 1))‖ +
              ‖((AStarAdj - AkAdj) (d (k + 1)))‖ := norm_add_le _ _
        _ = sumBound k := by simp [sumBound, AkAdj]
    have hSumNonneg : 0 ≤ sumBound k := by
      positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hSumNonneg] using hPoint
  exact hTargetBigO.trans_isLittleO hSum

/-- Helper for Chapter12 Theorem 12.8.1: a fixed-adjoint version of the next-step constraint
coordinate estimate remains available under the stagewise local hypotheses. -/
lemma constraintGradientAdjoint_fixedNextError_isLittleO_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (Z : ℕ → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (Z k)
          (d k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
          (x (k + 2) - xStar)‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ :=
  constraintJacobianAdjoint_nextError_isLittleO_stagewiseLocal
    problem x d B Z xStar lambdaStar
    hConstraintContDiffAt
    hKKT h_stepDef h_update hx hStepBigO

/-- Helper for Chapter12 Theorem 12.8.1: if `x_k = xStar`, the stagewise reduced-Hessian step
must vanish using only the pointwise `C²` data stored in the SOSC package. -/
lemma reducedHessianStep_eq_zero_of_iterate_eq_root_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (Z : ℕ → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hObjectiveContDiffAt : ContDiffAt ℝ 2 problem.objective xStar)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (Z k)
          (d k))
    (hZ_isometry : ∀ k : ℕ, Isometry (Z k))
    (hB_invertible : ∀ k : ℕ, (B k).IsInvertible)
    {k : ℕ}
    (hxk : x k = xStar) :
    d k = 0 := by
  let AStar :
      Multiplier →L[ℝ] Point :=
    (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap
  have hStepAtStar :
      IsReducedHessianStep
        (gradient problem.objective xStar)
        AStar
        (problem.constraintVector xStar)
        (B k)
        (Z k)
        (d k) := by
    -- Rewrite the stage data once at the exact root.
    simpa [AStar, hxk] using h_stepDef k
  have hConstraintAtStar : problem.constraintVector xStar = 0 := by
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
  have hGradientAtStar :
      gradient problem.objective xStar =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lambdaStar := by
    have hStationarity := hKKT.stationarity
    rw [gradient_lagrangian_eq_objective_sub_constraintGradientMatrixAt
      problem xStar lambdaStar hObjectiveContDiffAt hConstraintContDiffAt] at hStationarity
    exact sub_eq_zero.mp hStationarity
  have hReducedGradientZero :
      (Z k).adjoint (gradient problem.objective xStar) = 0 := by
    have hConstraintImageZero :
        (Z k).adjoint
          (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lambdaStar) = 0 := by
      apply ext_inner_left ℝ
      intro u
      calc
        inner ℝ u
            ((Z k).adjoint
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lambdaStar)) =
            inner ℝ (Z k u)
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lambdaStar) := by
                simpa using
                  (ContinuousLinearMap.adjoint_inner_right
                    (Z k) u
                    (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lambdaStar))
        _ = inner ℝ (AStar.adjoint (Z k u)) lambdaStar := by
              simpa [AStar] using
                (ContinuousLinearMap.adjoint_inner_left AStar lambdaStar (Z k u)).symm
        _ = inner ℝ (0 : Multiplier) lambdaStar := by
              simp [hStepAtStar.reducedNullMap.mem_ker u]
        _ = inner ℝ u 0 := by simp
    rw [hGradientAtStar]
    exact hConstraintImageZero
  have hReducedCoordinateZero :
      (Z k).adjoint (d k) = 0 := by
    have hReducedEq :
        B k ((Z k).adjoint (d k)) = 0 := by
      calc
        B k ((Z k).adjoint (d k))
            = -((Z k).adjoint (gradient problem.objective xStar)) := hStepAtStar.reduced_eq
        _ = 0 := by simp [hReducedGradientZero]
    have hReducedEq' := congrArg (fun y ↦ (B k).inverse y) hReducedEq
    simpa [(hB_invertible k).inverse_apply_self] using hReducedEq'
  have hConstraintCoordinateZero :
      AStar.adjoint (d k) = 0 := by
    calc
      AStar.adjoint (d k) = -(problem.constraintVector xStar) := hStepAtStar.constraint_eq
      _ = 0 := by simp [hConstraintAtStar]
  rcases hStepAtStar.reducedNullMap.eq_apply (d k) hConstraintCoordinateZero with ⟨u, hu⟩
  have hZAdjComp :
      (Z k).adjoint ∘L (Z k) = 1 := by
    exact (ContinuousLinearMap.isometry_iff_adjoint_comp_self (Z k)).mp (hZ_isometry k)
  have huZero : u = 0 := by
    have hRecover : (Z k).adjoint ((Z k) u) = u := by
      simpa using congrArg (fun f : Reduced →L[ℝ] Reduced ↦ f u) hZAdjComp
    calc
      u = (Z k).adjoint ((Z k) u) := hRecover.symm
      _ = 0 := by simpa [hu] using hReducedCoordinateZero
  -- Both the reduced coordinate and its lifted image vanish, so the step itself is zero.
  calc
    d k = Z k u := hu.symm
    _ = 0 := by simp [huZero]

/-- Helper for Chapter12 Theorem 12.8.1: the pointwise-`C²` coercive lower bound at `xStar`
converts a fixed reduced-KKT limit-pair little-`o` estimate into the ambient two-step
iterate-error little-`o` estimate. -/
lemma ambientTwoStepError_isLittleO_of_reducedKktLimitPairAt
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hZStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (h_sosc :
      problem.toStandardPenaltyProblem.SqpSecondOrderSufficientCondition xStar lambdaStar)
    (hPair :
      (fun k ↦
        ‖WithLp.toLp 2
            (((ZAt xStar).adjoint
                (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
                  (x (k + 2) - xStar)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦ ‖x (k + 2) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
  obtain ⟨η, hη_pos, hLower⟩ :=
    reducedKktLimitOperator_hasLowerBoundAt
      problem ZAt xStar lambdaStar hConstraintContDiffAt hZStar_reducedNullMap h_sosc
  have hAmbientBigO :
      (fun k ↦ ‖x (k + 2) - xStar‖) =O[atTop]
        (fun k ↦
          ‖WithLp.toLp 2
              (((ZAt xStar).adjoint
                  (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
                    (x (k + 2) - xStar)),
                (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                  (x (k + 2) - xStar)))‖) := by
    refine IsBigO.of_bound η⁻¹ ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hScaled : η * ‖x (k + 2) - xStar‖ ≤
        ‖WithLp.toLp 2
            (((ZAt xStar).adjoint
                (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
                  (x (k + 2) - xStar)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)))‖ :=
      hLower (x (k + 2) - xStar)
    have hDiv :
        ‖x (k + 2) - xStar‖ ≤
          η⁻¹ *
            ‖WithLp.toLp 2
                (((ZAt xStar).adjoint
                    (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
                      (x (k + 2) - xStar)),
                  (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                    (x (k + 2) - xStar)))‖ := by
      calc
        ‖x (k + 2) - xStar‖ = η⁻¹ * (η * ‖x (k + 2) - xStar‖) := by
          field_simp [hη_pos.ne', mul_assoc]
        _ ≤
            η⁻¹ *
              ‖WithLp.toLp 2
                  (((ZAt xStar).adjoint
                      (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
                        (x (k + 2) - xStar)),
                    (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                      (x (k + 2) - xStar)))‖ := by
              gcongr
    have hRightNonneg :
        0 ≤
          η⁻¹ *
            ‖WithLp.toLp 2
                (((ZAt xStar).adjoint
                    (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
                      (x (k + 2) - xStar)),
                  (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                    (x (k + 2) - xStar)))‖ := by
      positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hRightNonneg] using hDiv
  -- Spend the pointwise fixed lower bound exactly as in the global coercive conversion.
  exact hAmbientBigO.trans_isLittleO hPair

/-- Helper for Chapter12 Theorem 12.8.1: once the fixed reduced-Hessian coordinate and the fixed
constraint coordinate are each little-`o` of the iterate error, the packaged `L²` reduced-KKT
pair is little-`o` as well. -/
lemma reducedKktLimitPair_isLittleO_of_coordinate_boundsAt
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (ZStar : Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (hFirst :
      (fun k ↦ ‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖)
    (hSecond :
      (fun k ↦
        ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖WithLp.toLp 2
          ((ZStar.adjoint (WStar (x (k + 2) - xStar)),
            (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
              (x (k + 2) - xStar)))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  have hPairSum :
      (fun k ↦
        ‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖ +
          ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
              (x (k + 2) - xStar)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    hFirst.add hSecond
  have hPairBigO :
      (fun k ↦
        ‖WithLp.toLp 2
            ((ZStar.adjoint (WStar (x (k + 2) - xStar)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)))‖) =O[atTop]
        (fun k ↦
          ‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖ +
            ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)‖) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.Eventually.of_forall ?_
    intro k
    -- Decompose the packaged pair into its axis components before spending the triangle
    -- inequality and rewriting both axis norms back to the two coordinates.
    have hPoint :
        ‖WithLp.toLp 2
            ((ZStar.adjoint (WStar (x (k + 2) - xStar)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)))‖ ≤
          ‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖ +
            ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)‖ := by
      have hPairDecomp :
          WithLp.toLp 2
              ((ZStar.adjoint (WStar (x (k + 2) - xStar)),
                (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                  (x (k + 2) - xStar))) =
            WithLp.toLp 2
                ((ZStar.adjoint (WStar (x (k + 2) - xStar)), (0 : Multiplier))) +
              WithLp.toLp 2
                ((0 : Reduced),
                  (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                    (x (k + 2) - xStar)) := by
        rw [← WithLp.toLp_add]
        simp
      calc
        ‖WithLp.toLp 2
              ((ZStar.adjoint (WStar (x (k + 2) - xStar)),
                (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                  (x (k + 2) - xStar)))‖
            =
          ‖WithLp.toLp 2
              ((ZStar.adjoint (WStar (x (k + 2) - xStar)), (0 : Multiplier))) +
            WithLp.toLp 2
              ((0 : Reduced),
                (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                  (x (k + 2) - xStar))‖ := by
                rw [hPairDecomp]
        _ ≤
            ‖WithLp.toLp 2
                ((ZStar.adjoint (WStar (x (k + 2) - xStar)), (0 : Multiplier)))‖ +
              ‖WithLp.toLp 2
                  ((0 : Reduced),
                    (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                      (x (k + 2) - xStar))‖ := norm_add_le _ _
        _ =
            ‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖ +
              ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                  (x (k + 2) - xStar)‖ := by
                rw [WithLp.norm_toLp_fst 2 Reduced Multiplier,
                  WithLp.norm_toLp_snd 2 Reduced Multiplier]
    have hSumNonneg :
        0 ≤
          ‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖ +
            ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)‖ := by
      positivity
    have hPoint' :
        ‖WithLp.toLp 2
            ((ZStar.adjoint (WStar (x (k + 2) - xStar)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)))‖ ≤
          |‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖ +
              ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                  (x (k + 2) - xStar)‖| := by
      calc
        ‖WithLp.toLp 2
            ((ZStar.adjoint (WStar (x (k + 2) - xStar)),
              (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)))‖
            ≤
          ‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖ +
            ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)‖ := hPoint
        _ = |‖ZStar.adjoint (WStar (x (k + 2) - xStar))‖ +
              ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                  (x (k + 2) - xStar)‖| := by
              rw [abs_of_nonneg hSumNonneg]
    simpa using hPoint'
  exact hPairBigO.trans_isLittleO hPairSum

/-- Helper for Chapter12 Theorem 12.8.1: a fixed-`A(xStar)ᵀ` next-error estimate upgrades to the
current Jacobian adjoint sampled at `x_(k+1)`. -/
lemma constraintGradientAdjoint_nextError_isLittleO_of_fixedCoordinateAt
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hFixed :
      (fun k ↦
        ‖(Matrix.toEuclideanLin
            (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(((Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
          (x (k + 2) - xStar))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
      LinearMap.toContinuousLinearMap
  let A : Point → Multiplier →L[ℝ] Point := fun y ↦
    matrixToCLM (problem.constraintGradientMatrix y)
  let AStarAdj : Point →L[ℝ] Multiplier := (A xStar).adjoint
  have hShift :
      Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate tail once so the current adjoint field is sampled at `k + 1`.
    exact hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO x d xStar h_update hStepBigO
  have hShiftStepBigO :
      (fun k ↦ ‖d (k + 1)‖) =O[atTop] fun k ↦ ‖x (k + 1) - xStar‖ := by
    -- Shift the step bound so the second application of the iterate-error lemma sees the same
    -- denominator.
    exact hStepBigO.comp_tendsto (Filter.tendsto_add_atTop_nat 1)
  have hNextBigOShift :
      (fun k ↦ ‖x (k + 2) - xStar‖) =O[atTop] fun k ↦ ‖x (k + 1) - xStar‖ := by
    -- Run the iterate-error bound once more on the shifted sequences.
    simpa [Nat.add_assoc] using
      iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO
        (fun k ↦ x (k + 1))
        (fun k ↦ d (k + 1))
        xStar
        (fun k ↦ h_update (k + 1))
        hShiftStepBigO
  have hNextBigO :
      (fun k ↦ ‖x (k + 2) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    hNextBigOShift.trans hIterateBigO
  have hAdjCont :
      ContinuousAt (fun y : Point ↦ (A y).adjoint) xStar := by
    -- Package continuity of the Jacobian-adjoint field once at `xStar`.
    exact
      constraintGradientAdjointField_continuousAtOfContDiffAt
        problem xStar hConstraintContDiffAt
  have hOpTendstoZero :
      Tendsto (fun y : Point ↦ ‖(A y).adjoint - AStarAdj‖) (nhds xStar) (nhds (0 : ℝ)) := by
    have hSubCont :
        ContinuousAt (fun y : Point ↦ (A y).adjoint - AStarAdj) xStar :=
      hAdjCont.sub continuousAt_const
    simpa [AStarAdj] using hSubCont.norm.tendsto
  have hOpLittleO :
      (fun y : Point ↦ ‖(A y).adjoint - AStarAdj‖) =o[nhds xStar]
        (fun _ : Point ↦ (1 : ℝ)) := by
    -- A continuous operator field has vanishing operator-norm perturbation against `1`.
    exact (isLittleO_one_iff ℝ).2 hOpTendstoZero
  have hOpAtTop :
      (fun k ↦ ‖(A (x (k + 1))).adjoint - AStarAdj‖) =o[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
    -- Reindex the operator-norm perturbation along the shifted iterate tail.
    refine (hOpLittleO.comp_tendsto hShift).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hPerturbation :
      (fun k ↦
        ‖(((A (x (k + 1))).adjoint - AStarAdj)
            (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ := by
    have hProduct :
        (fun k ↦ ‖(A (x (k + 1))).adjoint - AStarAdj‖ * ‖x (k + 2) - xStar‖) =o[atTop]
          fun k ↦ ‖x k - xStar‖ := by
      simpa using hOpAtTop.mul_isBigO hNextBigO
    -- Apply the operator-norm bound pointwise to the next-step error.
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [hProduct.bound hc] with k hk
    have hApplyBound :
        ‖((A (x (k + 1))).adjoint - AStarAdj) (x (k + 2) - xStar)‖ ≤
          ‖(A (x (k + 1))).adjoint - AStarAdj‖ * ‖x (k + 2) - xStar‖ := by
      exact ((A (x (k + 1))).adjoint - AStarAdj).le_opNorm (x (k + 2) - xStar)
    have hk' :
        ‖(A (x (k + 1))).adjoint - AStarAdj‖ * ‖x (k + 2) - xStar‖ ≤
          c * ‖x k - xStar‖ := by
      simpa [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
    simpa [A, matrixToCLM, AStarAdj, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hApplyBound.trans hk'
  let sumBound : ℕ → ℝ := fun k ↦
    ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
        (x (k + 2) - xStar)‖ +
      ‖(((A (x (k + 1))).adjoint - AStarAdj)
          (x (k + 2) - xStar))‖
  have hSum :
      sumBound =o[atTop] fun k ↦ ‖x k - xStar‖ :=
    hFixed.add hPerturbation
  have hTargetBigO :
      (fun k ↦
        ‖(((Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
            (x (k + 2) - xStar))‖) =O[atTop]
        sumBound := by
    refine Asymptotics.IsBigO.of_bound' <| Filter.Eventually.of_forall ?_
    intro k
    let AkAdj : Point →L[ℝ] Multiplier :=
      ((Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
    have hAStarAdjEq :
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint = AStarAdj := by
      -- Normalize the fixed linear adjoint to the continuous-linear-map adjoint once.
      simpa [AStarAdj, A, matrixToCLM] using
        (LinearMap.adjoint_eq_toCLM_adjoint
          (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)))
    have hAStarPoint :
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar) =
          AStarAdj (x (k + 2) - xStar) := by
      -- Evaluate the normalized fixed adjoint equality on the concrete next-step error.
      exact congrArg (fun f : Point →ₗ[ℝ] Multiplier ↦ f (x (k + 2) - xStar)) hAStarAdjEq
    have hDecomp :
        AkAdj (x (k + 2) - xStar) =
          AStarAdj (x (k + 2) - xStar) +
            ((AkAdj - AStarAdj) (x (k + 2) - xStar)) := by
      -- Split the current adjoint coordinate into the fixed coordinate plus the perturbation.
      calc
        AkAdj (x (k + 2) - xStar) =
            AStarAdj (x (k + 2) - xStar) +
              (AkAdj (x (k + 2) - xStar) - AStarAdj (x (k + 2) - xStar)) := by
                abel
        _ = AStarAdj (x (k + 2) - xStar) +
              ((AkAdj - AStarAdj) (x (k + 2) - xStar)) := by
                simp [AkAdj, sub_eq_add_neg]
    have hPoint :
        ‖AkAdj (x (k + 2) - xStar)‖ ≤ sumBound k := by
      calc
        ‖AkAdj (x (k + 2) - xStar)‖ =
            ‖AStarAdj (x (k + 2) - xStar) +
                ((AkAdj - AStarAdj) (x (k + 2) - xStar))‖ := by
                  rw [hDecomp]
        _ ≤
            ‖AStarAdj (x (k + 2) - xStar)‖ +
              ‖((AkAdj - AStarAdj) (x (k + 2) - xStar))‖ := norm_add_le _ _
        _ = ‖(Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint
                (x (k + 2) - xStar)‖ +
              ‖((AkAdj - AStarAdj) (x (k + 2) - xStar))‖ := by
                rw [← hAStarPoint]
        _ = sumBound k := by
              rfl
    have hSumNonneg : 0 ≤ sumBound k :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hPoint' : ‖AkAdj (x (k + 2) - xStar)‖ ≤ |sumBound k| := by
      simpa [abs_of_nonneg hSumNonneg] using hPoint
    simpa [AkAdj] using hPoint'
  exact hTargetBigO.trans_isLittleO hSum

/-- Helper for Chapter12 Theorem 12.8.1: once the current Jacobian-adjoint coordinate
`A(x_(k+1))ᵀ (x_(k+2) - xStar)` is normalized against the fixed `A(xStar)ᵀ` coordinate, it is
still little-`o` of the current iterate error. -/
lemma constraintGradientAdjoint_nextError_isLittleO_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (Z : ℕ → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hKKT : problem.IsKKTPoint xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (Z k)
          (d k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(((Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
          (x (k + 2) - xStar))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  -- First normalize the source estimate to the fixed adjoint coordinate `A(xStar)ᵀ`.
  have hFixed :
      (fun k ↦
        ‖(Matrix.toEuclideanLin
            (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    constraintGradientAdjoint_fixedNextError_isLittleO_stagewiseLocal
      problem x d B Z xStar lambdaStar
      hConstraintContDiffAt
      hKKT h_stepDef h_update hx hStepBigO
  -- Then transport that fixed-coordinate estimate to the current adjoint field.
  exact
    constraintGradientAdjoint_nextError_isLittleO_of_fixedCoordinateAt
      problem x d xStar hConstraintContDiffAt h_update hx hStepBigO hFixed

/-- Helper for Chapter12 Theorem 12.8.1: once the current reduced `WStar` coordinate and the
current Jacobian-adjoint coordinate are both little-`o`, the packaged stagewise `WithLp` pair is
little-`o` as well. -/
lemma currentReducedWStarConstraintPair_isLittleO_iterateError_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (Z : ℕ → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (hFirst :
      (fun k ↦ ‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖)
    (hSecond :
      (fun k ↦
        ‖(((Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
            (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖WithLp.toLp 2
          (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)),
            (((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
              (x (k + 2) - xStar))))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  have hPairSum :
      (fun k ↦
        ‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖ +
          ‖(((Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
              (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    hFirst.add hSecond
  have hPairBigO :
      (fun k ↦
        ‖WithLp.toLp 2
            (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)),
              (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))))‖) =O[atTop]
        (fun k ↦
          ‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖ +
            ‖(((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))‖) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.Eventually.of_forall ?_
    intro k
    have hPairDecomp :
        WithLp.toLp 2
            (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)),
              (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar)))) =
          WithLp.toLp 2
              (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)), (0 : Multiplier))) +
            WithLp.toLp 2
              ((0 : Reduced),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  (x (k + 2) - xStar))) := by
      rw [← WithLp.toLp_add]
      simp
    have hPoint :
        ‖WithLp.toLp 2
            (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)),
              (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))))‖ ≤
          ‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖ +
            ‖(((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))‖ := by
      calc
        ‖WithLp.toLp 2
            (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)),
              (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))))‖
            =
          ‖WithLp.toLp 2
              (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)), (0 : Multiplier))) +
                WithLp.toLp 2
                  ((0 : Reduced),
                    (((Matrix.toEuclideanLin
                          (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                      (x (k + 2) - xStar)))‖ := by
                        rw [hPairDecomp]
        _ ≤
            ‖WithLp.toLp 2
                (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)), (0 : Multiplier)))‖ +
              ‖WithLp.toLp 2
                  ((0 : Reduced),
                    (((Matrix.toEuclideanLin
                          (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                      (x (k + 2) - xStar)))‖ := norm_add_le _ _
        _ =
            ‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖ +
              ‖(((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  (x (k + 2) - xStar))‖ := by
                rw [WithLp.norm_toLp_fst 2 Reduced Multiplier,
                  WithLp.norm_toLp_snd 2 Reduced Multiplier]
    have hSumNonneg :
        0 ≤
          ‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖ +
            ‖(((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))‖ := by
      positivity
    have hPoint' :
        ‖WithLp.toLp 2
            (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)),
              (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))))‖ ≤
          |‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖ +
              ‖(((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  (x (k + 2) - xStar))‖| := by
      calc
        ‖WithLp.toLp 2
            (((Z (k + 1)).adjoint (WStar (x (k + 2) - xStar)),
              (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))))‖
            ≤
          ‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖ +
            ‖(((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))‖ := hPoint
        _ = |‖(Z (k + 1)).adjoint (WStar (x (k + 2) - xStar))‖ +
              ‖(((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  (x (k + 2) - xStar))‖| := by
              rw [abs_of_nonneg hSumNonneg]
    simpa using hPoint'
  exact hPairBigO.trans_isLittleO hPairSum

/-- Helper for Chapter12 Theorem 12.8.1: the current reduced `WStar` next-error coordinate
splits into the concrete step `WStar d_(k+1)` term, the shifted reduced model-error term, and
the shifted reduced-gradient residual. This is the exact source decomposition behind
`(12.8.30)`-`(12.8.31)` before any asymptotic estimates are applied. -/
lemma currentReducedWStarCoordinate_decomposition_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (k : ℕ) :
    (ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)) =
      ((ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
          B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) -
        (ZAt (x (k + 1))).adjoint
          (gradient problem.objective (x (k + 1)) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
            WStar (x (k + 1) - xStar)) := by
  let stepData := h_stepDef (k + 1)
  have hUpdateDecomp :
      x (k + 2) - xStar = d (k + 1) + (x (k + 1) - xStar) := by
    -- Rewrite the next error through the exact iterate update once.
    rw [h_update (k + 1)]
    abel
  have hReducedEq :
      -(B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) =
        (ZAt (x (k + 1))).adjoint (gradient problem.objective (x (k + 1))) := by
    -- The reduced-Hessian step equation identifies the current reduced gradient term.
    simpa [stepData] using congrArg Neg.neg stepData.reduced_eq
  have hConstraintImageZero :
      (ZAt (x (k + 1))).adjoint
          (Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (x (k + 1))) lambdaStar) = 0 := by
    -- The current reduced-null map kills the current Jacobian image exactly.
    simpa [stepData] using
      reducedNullMap_adjoint_apply_image_eq_zero
        ((Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap)
        (ZAt (x (k + 1)))
        stepData.reducedNullMap
        lambdaStar
  have hCancel :
      -(B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) -
          (ZAt (x (k + 1))).adjoint (gradient problem.objective (x (k + 1))) =
        0 := by
    rw [hReducedEq]
    abel
  have hResidualDecomp :
      ((ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
          B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) -
        (ZAt (x (k + 1))).adjoint
          (gradient problem.objective (x (k + 1)) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
            WStar (x (k + 1) - xStar)) =
        (ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) +
          (ZAt (x (k + 1))).adjoint (WStar (x (k + 1) - xStar)) := by
    -- Expand the shifted reduced-gradient residual and spend the exact reduced-step identities.
    calc
      ((ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
            B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) -
          (ZAt (x (k + 1))).adjoint
            (gradient problem.objective (x (k + 1)) -
              Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
              WStar (x (k + 1) - xStar)) =
          (ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
            B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1))) -
            ((ZAt (x (k + 1))).adjoint (gradient problem.objective (x (k + 1))) -
              (ZAt (x (k + 1))).adjoint
                (Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1))) lambdaStar) -
              (ZAt (x (k + 1))).adjoint (WStar (x (k + 1) - xStar))) := by
              simp
      _ = (ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
            B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1))) -
            (ZAt (x (k + 1))).adjoint (gradient problem.objective (x (k + 1))) +
            (ZAt (x (k + 1))).adjoint
              (Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (x (k + 1))) lambdaStar) +
            (ZAt (x (k + 1))).adjoint (WStar (x (k + 1) - xStar)) := by
              abel
      _ = (ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) +
            (-(B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) -
              (ZAt (x (k + 1))).adjoint (gradient problem.objective (x (k + 1))) +
              (ZAt (x (k + 1))).adjoint
                (Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (x (k + 1))) lambdaStar) +
              (ZAt (x (k + 1))).adjoint (WStar (x (k + 1) - xStar))) := by
              abel
      _ = (ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) +
            (-(B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) -
              (ZAt (x (k + 1))).adjoint (gradient problem.objective (x (k + 1))) +
              0 +
              (ZAt (x (k + 1))).adjoint (WStar (x (k + 1) - xStar))) := by
              rw [hConstraintImageZero]
      _ = (ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) +
            (ZAt (x (k + 1))).adjoint (WStar (x (k + 1) - xStar)) := by
              rw [hCancel]
              abel
  -- This is the exact source decomposition `(12.8.30)` before asymptotic estimates.
  calc
    (ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)) =
        (ZAt (x (k + 1))).adjoint
          (WStar (d (k + 1) + (x (k + 1) - xStar))) := by
            rw [hUpdateDecomp]
    _ = (ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) +
          (ZAt (x (k + 1))).adjoint (WStar (x (k + 1) - xStar)) := by
            simp
    _ = ((ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
            B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) -
          (ZAt (x (k + 1))).adjoint
            (gradient problem.objective (x (k + 1)) -
              Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
              WStar (x (k + 1) - xStar)) := by
            rw [← hResidualDecomp]

/-- Helper for Chapter12 Theorem 12.8.1: once the current reduced `WStar` coordinate is
little-`o` of the iterate error and the source-faithful stagewise `WStar`/constraint pair for
`x ↦ ZAt x` has a tail coercive lower bound, the existing pair packager and ambient conversion
lemmas finish the two-step estimate. -/
lemma ambientTwoStepError_isLittleO_of_stagewiseBounds
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (hFirst :
      (fun k ↦ ‖(ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖)
    (hSecond :
      (fun k ↦
        ‖(((Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
            (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖)
    (hLower :
      ∃ η > 0, ∀ᶠ k in atTop, ∀ p : Point,
        η * ‖p‖ ≤
          ‖WithLp.toLp 2
              (((ZAt (x (k + 1))).adjoint (WStar p),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  p)))‖) :
    (fun k ↦ ‖x (k + 2) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
  -- Package the two stagewise coordinates into the canonical `WithLp` pair before applying the
  -- tail coercive lower bound.
  have hPair :=
    currentReducedWStarConstraintPair_isLittleO_iterateError_stagewiseLocal
      problem x (fun k ↦ ZAt (x k)) WStar xStar hFirst hSecond
  obtain ⟨η, hη_pos, hLowerTail⟩ := hLower
  have hAmbientBigO :
      (fun k ↦ ‖x (k + 2) - xStar‖) =O[atTop]
        (fun k ↦
          ‖WithLp.toLp 2
              (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  (x (k + 2) - xStar))))‖) := by
    refine IsBigO.of_bound η⁻¹ ?_
    filter_upwards [hLowerTail] with k hk
    have hScaled :
        η * ‖x (k + 2) - xStar‖ ≤
          ‖WithLp.toLp 2
              (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  (x (k + 2) - xStar))))‖ :=
      hk (x (k + 2) - xStar)
    have hDiv :
        ‖x (k + 2) - xStar‖ ≤
          η⁻¹ *
            ‖WithLp.toLp 2
                (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                  (((Matrix.toEuclideanLin
                        (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                    (x (k + 2) - xStar))))‖ := by
      calc
        ‖x (k + 2) - xStar‖ = η⁻¹ * (η * ‖x (k + 2) - xStar‖) := by
          field_simp [hη_pos.ne', mul_assoc]
        _ ≤
            η⁻¹ *
              ‖WithLp.toLp 2
                  (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                    (((Matrix.toEuclideanLin
                          (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                      (x (k + 2) - xStar))))‖ := by
                gcongr
    have hRightNonneg :
        0 ≤
          η⁻¹ *
            ‖WithLp.toLp 2
                (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                  (((Matrix.toEuclideanLin
                        (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                    (x (k + 2) - xStar))))‖ := by
      positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hRightNonneg] using hDiv
  -- Spend the tail coercive estimate only after the stagewise pair itself is little-`o`.
  exact hAmbientBigO.trans_isLittleO hPair

/-- Helper for Chapter12 Theorem 12.8.1: the fixed reduced-KKT coercive bound at `xStar`
persists along the shifted iterate tail for the current `WStar`/constraint pair induced by
`x ↦ ZAt x`. -/
lemma currentReducedWStarConstraintPair_hasLowerBound_eventuallyAt
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hx : Tendsto x atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hZAt_xStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (hSosc :
      problem.toStandardPenaltyProblem.SqpSecondOrderSufficientCondition xStar lambdaStar) :
    ∃ η > 0, ∀ᶠ k in atTop, ∀ p : Point,
      η * ‖p‖ ≤
        ‖WithLp.toLp 2
            (((ZAt (x (k + 1))).adjoint
                (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar p),
              (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                p)))‖ := by
  let WStar : Point →L[ℝ] Point :=
    problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
  let AAdj : Point → Point →L[ℝ] Multiplier := fun y ↦
    ((Matrix.toEuclideanLin (problem.constraintGradientMatrix y)).toContinuousLinearMap).adjoint
  obtain ⟨η0, hη0_pos, hLower0⟩ :=
    reducedKktLimitOperator_hasLowerBoundAt
      problem ZAt xStar lambdaStar hConstraintContDiffAt hZAt_xStar_reducedNullMap hSosc
  let η : ℝ := η0 / 2
  have hη_pos : 0 < η := by
    dsimp [η]
    positivity
  have hAAdjCont : ContinuousAt AAdj xStar := by
    -- The current Jacobian adjoint field is continuous at `xStar` in the owner spelling used by
    -- the stagewise pair.
    simpa [AAdj] using
      constraintGradientAdjointField_continuousAtOfContDiffAt
        problem xStar hConstraintContDiffAt
  have hZAdjCont : ContinuousAt (fun y : Point ↦ (ZAt y).adjoint) xStar := by
    -- The reduced-space owner is continuous at `xStar`, so its adjoint field is continuous too.
    exact
      (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hZAt_continuousAt)
  let M : ℝ := ‖WStar‖ + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have hZDiffTendsto :
      Tendsto (fun y : Point ↦ ‖(ZAt y).adjoint - (ZAt xStar).adjoint‖) (nhds xStar)
        (nhds (0 : ℝ)) := by
    have hSubCont :
        ContinuousAt (fun y : Point ↦ (ZAt y).adjoint - (ZAt xStar).adjoint) xStar :=
      hZAdjCont.sub continuousAt_const
    simpa using hSubCont.norm.tendsto
  have hADiffTendsto :
      Tendsto (fun y : Point ↦ ‖AAdj y - AAdj xStar‖) (nhds xStar) (nhds (0 : ℝ)) := by
    have hSubCont :
        ContinuousAt (fun y : Point ↦ AAdj y - AAdj xStar) xStar :=
      hAAdjCont.sub continuousAt_const
    simpa using hSubCont.norm.tendsto
  have hZSmall :
      ∀ᶠ y in nhds xStar,
        ‖(ZAt y).adjoint - (ZAt xStar).adjoint‖ ≤ η / (2 * M) := by
    have hZSmallLt :
        ∀ᶠ y in nhds xStar,
          ‖(ZAt y).adjoint - (ZAt xStar).adjoint‖ < η / (2 * M) := by
      have hBoundPos : 0 < η / (2 * M) := by
        positivity
      exact hZDiffTendsto.eventually (Iio_mem_nhds hBoundPos)
    filter_upwards [hZSmallLt] with y hy
    simpa [Metric.mem_ball, dist_eq_norm] using le_of_lt hy
  have hASmall :
      ∀ᶠ y in nhds xStar, ‖AAdj y - AAdj xStar‖ ≤ η / 2 := by
    have hASmallLt :
        ∀ᶠ y in nhds xStar, ‖AAdj y - AAdj xStar‖ < η / 2 := by
      exact hADiffTendsto.eventually (Iio_mem_nhds (half_pos hη_pos))
    filter_upwards [hASmallLt] with y hy
    simpa [Metric.mem_ball, dist_eq_norm] using le_of_lt hy
  have hxShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate sequence once so both coordinate perturbations are evaluated at
    -- the same current stage.
    exact hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hZTail :
      ∀ᶠ k in atTop,
        ‖(ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint‖ ≤ η / (2 * M) :=
    hxShift.eventually hZSmall
  have hATail :
      ∀ᶠ k in atTop, ‖AAdj (x (k + 1)) - AAdj xStar‖ ≤ η / 2 :=
    hxShift.eventually hASmall
  refine ⟨η, hη_pos, ?_⟩
  filter_upwards [hZTail, hATail] with k hkZ hkA p
  let pairStar : WithLp 2 (Reduced × Multiplier) :=
    WithLp.toLp 2 (((ZAt xStar).adjoint (WStar p), AAdj xStar p))
  let pairCurr : WithLp 2 (Reduced × Multiplier) :=
    WithLp.toLp 2 (((ZAt (x (k + 1))).adjoint (WStar p), AAdj (x (k + 1)) p))
  have hFirstDiff :
      ‖(ZAt xStar).adjoint (WStar p) - (ZAt (x (k + 1))).adjoint (WStar p)‖ ≤
        (η / 2) * ‖p‖ := by
    calc
      ‖(ZAt xStar).adjoint (WStar p) - (ZAt (x (k + 1))).adjoint (WStar p)‖ =
          ‖((ZAt xStar).adjoint - (ZAt (x (k + 1))).adjoint) (WStar p)‖ := by
            simp [sub_eq_add_neg]
      _ ≤ ‖(ZAt xStar).adjoint - (ZAt (x (k + 1))).adjoint‖ * ‖WStar p‖ := by
            exact ((ZAt xStar).adjoint - (ZAt (x (k + 1))).adjoint).le_opNorm (WStar p)
      _ = ‖(ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint‖ * ‖WStar p‖ := by
            rw [norm_sub_rev]
      _ ≤ ‖(ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint‖ * (‖WStar‖ * ‖p‖) := by
            gcongr
            exact WStar.le_opNorm p
      _ ≤ (η / (2 * M)) * (‖WStar‖ * ‖p‖) := by
            gcongr
      _ ≤ (η / (2 * M)) * (M * ‖p‖) := by
            gcongr
            exact le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)
      _ = (η / 2) * ‖p‖ := by
            field_simp [M, hM_pos.ne', mul_assoc]
  have hSecondDiff :
      ‖AAdj xStar p - AAdj (x (k + 1)) p‖ ≤ (η / 2) * ‖p‖ := by
    calc
      ‖AAdj xStar p - AAdj (x (k + 1)) p‖ =
          ‖(AAdj xStar - AAdj (x (k + 1))) p‖ := by
            simp [AAdj, sub_eq_add_neg]
      _ ≤ ‖AAdj xStar - AAdj (x (k + 1))‖ * ‖p‖ := by
            exact (AAdj xStar - AAdj (x (k + 1))).le_opNorm p
      _ = ‖AAdj (x (k + 1)) - AAdj xStar‖ * ‖p‖ := by
            rw [norm_sub_rev]
      _ ≤ (η / 2) * ‖p‖ := by
            gcongr
  have hPairDiff :
      ‖pairStar - pairCurr‖ ≤ η * ‖p‖ := by
    have hPairDecomp :
        pairStar - pairCurr =
          WithLp.toLp 2
            (((ZAt xStar).adjoint (WStar p) - (ZAt (x (k + 1))).adjoint (WStar p),
              AAdj xStar p - AAdj (x (k + 1)) p)) := by
      rw [← WithLp.toLp_sub]
      simp
    calc
      ‖pairStar - pairCurr‖ =
          ‖WithLp.toLp 2
              (((ZAt xStar).adjoint (WStar p) - (ZAt (x (k + 1))).adjoint (WStar p),
                AAdj xStar p - AAdj (x (k + 1)) p))‖ := by
                  rw [hPairDecomp]
      _ =
          ‖WithLp.toLp 2
              (((ZAt xStar).adjoint (WStar p) - (ZAt (x (k + 1))).adjoint (WStar p),
                (0 : Multiplier))) +
            WithLp.toLp 2
              ((0 : Reduced), AAdj xStar p - AAdj (x (k + 1)) p)‖ := by
                  rw [← WithLp.toLp_add]
                  simp
      _ ≤
          ‖WithLp.toLp 2
              (((ZAt xStar).adjoint (WStar p) - (ZAt (x (k + 1))).adjoint (WStar p),
                (0 : Multiplier)))‖ +
            ‖WithLp.toLp 2
                ((0 : Reduced), AAdj xStar p - AAdj (x (k + 1)) p)‖ := by
                  exact norm_add_le _ _
      _ =
          ‖(ZAt xStar).adjoint (WStar p) - (ZAt (x (k + 1))).adjoint (WStar p)‖ +
            ‖AAdj xStar p - AAdj (x (k + 1)) p‖ := by
              rw [WithLp.norm_toLp_fst 2 Reduced Multiplier,
                WithLp.norm_toLp_snd 2 Reduced Multiplier]
      _ ≤ (η / 2) * ‖p‖ + (η / 2) * ‖p‖ := by
            gcongr
      _ = η * ‖p‖ := by ring
  have hTriangle :
      ‖pairStar‖ ≤ ‖pairCurr‖ + ‖pairStar - pairCurr‖ := by
    calc
      ‖pairStar‖ = ‖pairCurr + (pairStar - pairCurr)‖ := by
        congr 1
        abel
      _ ≤ ‖pairCurr‖ + ‖pairStar - pairCurr‖ := norm_add_le _ _
  have hAAdjStar :
      AAdj xStar p =
        (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p := by
    change
      (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
        p) =
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint p
    rw [← LinearMap.adjoint_toContinuousLinearMap
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))]
    rfl
  have hLowerStar :
      η0 * ‖p‖ ≤ ‖pairStar‖ := by
    simpa [pairStar, WStar, AAdj, hAAdjStar] using hLower0 p
  have hPairCurrNonneg : 0 ≤ ‖pairCurr‖ := norm_nonneg _
  have hNormNonneg : 0 ≤ ‖p‖ := norm_nonneg _
  have hPairUpper :
      ‖pairStar‖ ≤ ‖pairCurr‖ + (η0 / 2) * ‖p‖ := by
    calc
      ‖pairStar‖ ≤ ‖pairCurr‖ + ‖pairStar - pairCurr‖ := hTriangle
      _ ≤ ‖pairCurr‖ + (η0 / 2) * ‖p‖ := by
            dsimp [η] at hPairDiff
            gcongr
  have hCurrHalf :
      (η0 / 2) * ‖p‖ ≤ ‖pairCurr‖ := by
    nlinarith [hLowerStar, hPairUpper, hPairCurrNonneg, hNormNonneg, hη0_pos]
  have hCurr :
      η * ‖p‖ ≤ ‖pairCurr‖ := by
    simpa [η] using hCurrHalf
  simpa [pairCurr, WStar, AAdj] using hCurr

/-- Helper for Chapter12 Theorem 12.8.1: the concrete current reduced `WStar` step defect is
bounded by the four source-faithful perturbation coordinates obtained by comparing the current
reduced owner `Zk` with the fixed owner `ZStar`. -/
lemma currentReducedWStarConcreteStep_le
    (WStar : Point →L[ℝ] Point)
    (BNext : Reduced →L[ℝ] Reduced)
    (ZStar Zk : Reduced →L[ℝ] Point)
    (dNext : Point) :
    ‖Zk.adjoint (WStar dNext) - BNext (Zk.adjoint dNext)‖ ≤
      ‖((Zk.adjoint - ZStar.adjoint) (WStar dNext))‖ +
        (‖ZStar.adjoint (WStar (dNext - Zk (Zk.adjoint dNext)))‖ +
          (‖ZStar.adjoint (WStar ((Zk - ZStar) (Zk.adjoint dNext)))‖ +
            ‖(BNext - ZStar.adjoint.comp (WStar.comp ZStar)) (Zk.adjoint dNext)‖)) := by
  let zk : Reduced := Zk.adjoint dNext
  let rk : Point := dNext - Zk zk
  let deltaZ : Reduced →L[ℝ] Point := Zk - ZStar
  let reducedModelMismatch : Reduced :=
    (BNext - ZStar.adjoint.comp (WStar.comp ZStar)) zk
  have hDecomp₁ :
      Zk.adjoint (WStar dNext) - BNext zk =
        ((Zk.adjoint - ZStar.adjoint) (WStar dNext)) +
          (ZStar.adjoint (WStar dNext) - BNext zk) := by
    simp [sub_eq_add_neg]
  have hDecomp₂ :
      ZStar.adjoint (WStar dNext) - BNext zk =
        ZStar.adjoint (WStar rk) +
          (ZStar.adjoint (WStar (Zk zk)) - BNext zk) := by
    have hd : dNext = Zk zk + rk := by
      simp [rk]
    calc
      ZStar.adjoint (WStar dNext) - BNext zk =
          ZStar.adjoint (WStar (Zk zk + rk)) - BNext zk := by rw [hd]
      _ = ZStar.adjoint (WStar (Zk zk)) + ZStar.adjoint (WStar rk) - BNext zk := by
            simp
      _ = ZStar.adjoint (WStar rk) + (ZStar.adjoint (WStar (Zk zk)) - BNext zk) := by
            abel
  have hSplit :
      Zk zk = deltaZ zk + ZStar zk := by
    dsimp [deltaZ]
    change Zk zk = (Zk zk - ZStar zk) + ZStar zk
    abel
  calc
    ‖Zk.adjoint (WStar dNext) - BNext zk‖ =
        ‖((Zk.adjoint - ZStar.adjoint) (WStar dNext)) +
            (ZStar.adjoint (WStar dNext) - BNext zk)‖ := by
              rw [hDecomp₁]
    _ ≤
        ‖((Zk.adjoint - ZStar.adjoint) (WStar dNext))‖ +
          ‖ZStar.adjoint (WStar dNext) - BNext zk‖ := by
            exact norm_add_le _ _
    _ ≤
        ‖((Zk.adjoint - ZStar.adjoint) (WStar dNext))‖ +
          (‖ZStar.adjoint (WStar rk)‖ +
            ‖ZStar.adjoint (WStar (Zk zk)) - BNext zk‖) := by
              gcongr
              rw [hDecomp₂]
              exact norm_add_le _ _
    _ ≤
        ‖((Zk.adjoint - ZStar.adjoint) (WStar dNext))‖ +
          (‖ZStar.adjoint (WStar rk)‖ +
            (‖ZStar.adjoint (WStar (deltaZ zk))‖ + ‖reducedModelMismatch‖)) := by
              gcongr
              calc
                ‖ZStar.adjoint (WStar (Zk zk)) - BNext zk‖ =
                    ‖ZStar.adjoint (WStar (deltaZ zk)) +
                        ((ZStar.adjoint.comp (WStar.comp ZStar)) zk - BNext zk)‖ := by
                          congr 1
                          calc
                            ZStar.adjoint (WStar (Zk zk)) - BNext zk =
                                ZStar.adjoint (WStar (deltaZ zk + ZStar zk)) - BNext zk := by
                                  rw [hSplit]
                            _ =
                                (ZStar.adjoint (WStar (deltaZ zk)) +
                                  (ZStar.adjoint.comp (WStar.comp ZStar)) zk) - BNext zk := by
                                    rw [WStar.map_add, ZStar.adjoint.map_add]
                                    rfl
                            _ = ZStar.adjoint (WStar (deltaZ zk)) +
                                ((ZStar.adjoint.comp (WStar.comp ZStar)) zk - BNext zk) := by
                                  abel
                _ ≤ ‖ZStar.adjoint (WStar (deltaZ zk))‖ +
                      ‖(ZStar.adjoint.comp (WStar.comp ZStar)) zk - BNext zk‖ := by
                        exact norm_add_le _ _
                _ = ‖ZStar.adjoint (WStar (deltaZ zk))‖ + ‖reducedModelMismatch‖ := by
                      have hMismatch :
                          (ZStar.adjoint.comp (WStar.comp ZStar)) zk - BNext zk =
                            -reducedModelMismatch := by
                        dsimp [reducedModelMismatch]
                        exact
                          (neg_sub (BNext zk) ((ZStar.adjoint.comp (WStar.comp ZStar)) zk)).symm
                      rw [hMismatch, norm_neg]
    _ = ‖((Zk.adjoint - ZStar.adjoint) (WStar dNext))‖ +
          (‖ZStar.adjoint (WStar (dNext - Zk zk))‖ +
            (‖ZStar.adjoint (WStar ((Zk - ZStar) zk))‖ + ‖reducedModelMismatch‖)) := by
              rfl
    _ = ‖((Zk.adjoint - ZStar.adjoint) (WStar dNext))‖ +
          (‖ZStar.adjoint (WStar (dNext - Zk (Zk.adjoint dNext)))‖ +
            (‖ZStar.adjoint (WStar ((Zk - ZStar) (Zk.adjoint dNext)))‖ +
              ‖(BNext - ZStar.adjoint.comp (WStar.comp ZStar)) (Zk.adjoint dNext)‖)) := by
                rfl

/-- Helper for Chapter12 Theorem 12.8.1: the shifted fixed-output model-error term coming from
`(12.8.27)` is already little-`o` on the current iterate-error scale. -/
lemma shiftedFixedOutput_isLittleO_iterateError_stagewiseLocal
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hShiftedModelError :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
            ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖) :
    (fun k ↦
      ‖((B (k + 1) -
          (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
          ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  have hShiftStepBigO :
      (fun k ↦ ‖d (k + 1)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- Shift the step bound once and normalize back to the current iterate-error scale.
    exact (hStepBigO.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).trans hIterateBigO
  have hShifted :
      (fun k ↦
        ‖((B (k + 1) -
            (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
            ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖) =o[atTop]
        fun k ↦ ‖d (k + 1)‖ := by
    -- Reindex the source hypothesis along the shifted stage `k + 1`.
    refine (hShiftedModelError.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  -- Spend the shifted step bound only after the numerator is in the exact source spelling.
  exact hShifted.trans_isBigO hShiftStepBigO

/-- Helper for Chapter12 Theorem 12.8.1: the current reduced coordinate `Z_(k+1)ᵀ d_(k+1)` is
bounded by the current iterate error. -/
lemma currentReducedCoordinate_isBigO_iterateError_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦ ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖) =O[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  have hShiftStepBigO :
      (fun k ↦ ‖d (k + 1)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- Shift the step bound once before comparing it to the shifted reduced coordinate.
    exact (hStepBigO.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).trans hIterateBigO
  have hReducedCoordinateBigOToShift :
      (fun k ↦ ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖) =O[atTop]
        fun k ↦ ‖d (k + 1)‖ := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    let Ak : Multiplier →L[ℝ] Point :=
      ((Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap)
    let Ksub : Submodule ℝ Point := Ak.adjoint.ker
    have hCoordBound :
        ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖ ≤ ‖d (k + 1)‖ := by
      -- Rewrite the current reduced coordinate as the norm of the orthogonal star projection.
      calc
        ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖ = ‖Ksub.starProjection (d (k + 1))‖ := by
          simpa [Ak, Ksub] using
            reducedNullMap_adjoint_norm_eq_starProjection_norm
              Ak
              (ZAt (x (k + 1)))
              ((h_stepDef (k + 1)).reducedNullMap)
              (hZAt_isometry (k + 1))
              (d (k + 1))
        _ ≤ ‖d (k + 1)‖ := Ksub.norm_starProjection_apply_le (d (k + 1))
    simpa using hCoordBound
  -- Combine the projection bound with the shifted step estimate.
  exact hReducedCoordinateBigOToShift.trans hShiftStepBigO

/-- Helper for Chapter12 Theorem 12.8.1: the current-vs-fixed adjoint perturbation applied to the
shifted `WStar d_(k+1)` term is little-`o` of the current iterate error. -/
lemma currentReducedAdjointPerturbation_isLittleO_stagewiseLocal
    (x d : ℕ → Point)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (hShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(((ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint) (WStar (d (k + 1))))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  have hShiftStepBigO :
      (fun k ↦ ‖d (k + 1)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- Shift the step bound once before composing it with the fixed operator `WStar`.
    exact (hStepBigO.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).trans hIterateBigO
  have hZAdjCont : ContinuousAt (fun y : Point ↦ (ZAt y).adjoint) xStar := by
    -- The adjoint field inherits continuity from the source reduced-space owner `x ↦ ZAt x`.
    exact
      (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hZAt_continuousAt)
  have hZAdjDiffAtTop :
      (fun k ↦ ‖(ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint‖) =o[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hOpTendstoZero :
        Tendsto (fun y : Point ↦ ‖(ZAt y).adjoint - (ZAt xStar).adjoint‖) (nhds xStar)
          (nhds (0 : ℝ)) := by
      have hSubCont :
          ContinuousAt (fun y : Point ↦ (ZAt y).adjoint - (ZAt xStar).adjoint) xStar :=
        hZAdjCont.sub continuousAt_const
      simpa using hSubCont.norm.tendsto
    have hOpLittleO :
        (fun y : Point ↦ ‖(ZAt y).adjoint - (ZAt xStar).adjoint‖) =o[nhds xStar]
          (fun _ : Point ↦ (1 : ℝ)) := by
      exact (isLittleO_one_iff ℝ).2 hOpTendstoZero
    -- Reindex the adjoint perturbation along the shifted iterate tail.
    refine (hOpLittleO.comp_tendsto hShift).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hWStepBigO :
      (fun k ↦ ‖WStar (d (k + 1))‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
    have hWStepBigOToShift :
        (fun k ↦ ‖WStar (d (k + 1))‖) =O[atTop] fun k ↦ ‖d (k + 1)‖ := by
      -- Spend the fixed operator norm only on the shifted step sequence.
      refine Asymptotics.IsBigO.of_bound ‖WStar‖ ?_
      refine Filter.Eventually.of_forall fun k ↦ ?_
      simpa using WStar.le_opNorm (d (k + 1))
    exact hWStepBigOToShift.trans hShiftStepBigO
  have hProduct :
      (fun k ↦
        ‖(ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint‖ * ‖WStar (d (k + 1))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
    -- The product form is the canonical operator-norm control for the adjoint perturbation.
    simpa using hZAdjDiffAtTop.mul_isBigO hWStepBigO
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hProduct.bound hc] with k hk
  have hApplyBound :
      ‖(((ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint) (WStar (d (k + 1))))‖ ≤
        ‖(ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint‖ * ‖WStar (d (k + 1))‖ := by
    exact ((ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint).le_opNorm (WStar (d (k + 1)))
  have hk' :
      ‖(ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint‖ * ‖WStar (d (k + 1))‖ ≤
        c * ‖x k - xStar‖ := by
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hApplyBound.trans hk'

/-- Helper for Chapter12 Theorem 12.8.1: the current-vs-fixed owner mismatch applied to the
current reduced coordinate is little-`o` of the current iterate error. -/
lemma currentReducedProjectionMismatchVector_isLittleO_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (hShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(ZAt (x (k + 1)) - ZAt xStar) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  have hReducedCoordinateBigO :
      (fun k ↦ ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖) =O[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    currentReducedCoordinate_isBigO_iterateError_stagewiseLocal
      problem x d B ZAt xStar h_stepDef hZAt_isometry hStepBigO hIterateBigO
  have hZDiffAtTop :
      (fun k ↦ ‖ZAt (x (k + 1)) - ZAt xStar‖) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hOpTendstoZero :
        Tendsto (fun y : Point ↦ ‖ZAt y - ZAt xStar‖) (nhds xStar) (nhds (0 : ℝ)) := by
      have hSubCont :
          ContinuousAt (fun y : Point ↦ ZAt y - ZAt xStar) xStar :=
        hZAt_continuousAt.sub continuousAt_const
      simpa using hSubCont.norm.tendsto
    have hOpLittleO :
        (fun y : Point ↦ ‖ZAt y - ZAt xStar‖) =o[nhds xStar] (fun _ : Point ↦ (1 : ℝ)) := by
      exact (isLittleO_one_iff ℝ).2 hOpTendstoZero
    -- Reindex the owner perturbation along the shifted iterate tail.
    refine (hOpLittleO.comp_tendsto hShift).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hProduct :
      (fun k ↦
        ‖ZAt (x (k + 1)) - ZAt xStar‖ * ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ := by
    -- The owner perturbation is controlled by the operator norm times the current reduced
    -- coordinate size.
    simpa using hZDiffAtTop.mul_isBigO hReducedCoordinateBigO
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hProduct.bound hc] with k hk
  have hApplyBound :
      ‖(ZAt (x (k + 1)) - ZAt xStar) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖ ≤
        ‖ZAt (x (k + 1)) - ZAt xStar‖ * ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖ := by
    exact (ZAt (x (k + 1)) - ZAt xStar).le_opNorm ((ZAt (x (k + 1))).adjoint (d (k + 1)))
  have hk' :
      ‖ZAt (x (k + 1)) - ZAt xStar‖ * ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖ ≤
        c * ‖x k - xStar‖ := by
    have hProductNonneg :
        0 ≤ ‖ZAt (x (k + 1)) - ZAt xStar‖ * ‖(ZAt (x (k + 1))).adjoint (d (k + 1))‖ := by
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hk' := hk
    rw [Real.norm_eq_abs, abs_of_nonneg hProductNonneg] at hk'
    have hNormErr : ‖‖x k - xStar‖‖ = ‖x k - xStar‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [hNormErr] at hk'
    exact hk'
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hApplyBound.trans hk'

/-- Helper for Chapter12 Theorem 12.8.1: the four source-faithful perturbation coordinates in
`(12.8.30)` together form a little-`o` remainder on the current iterate-error scale. -/
lemma currentReducedWStarPerturbationSum_isLittleO_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (hShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hConstraintRemainderSmall :
      (fun k ↦
        ‖d (k + 1) -
            ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖)
    (hShiftedModelError :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
            ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖) :
    (fun k ↦
      ‖(((ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint) (WStar (d (k + 1))))‖ +
        (‖((ZAt xStar).adjoint.comp WStar)
            (d (k + 1) -
              ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖ +
          (‖((ZAt xStar).adjoint.comp WStar)
              ((ZAt (x (k + 1)) - ZAt xStar) ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖ +
            ‖((B (k + 1) -
                (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
                ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖))) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let TStar : Point →L[ℝ] Reduced := (ZAt xStar).adjoint.comp WStar
  have hShiftedFixedOutput :
      (fun k ↦
        ‖((B (k + 1) -
            (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
            ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    shiftedFixedOutput_isLittleO_iterateError_stagewiseLocal
      x d B ZAt WStar xStar hStepBigO hIterateBigO hShiftedModelError
  have hAdjointPerturbation :
      (fun k ↦
        ‖(((ZAt (x (k + 1))).adjoint - (ZAt xStar).adjoint) (WStar (d (k + 1))))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    currentReducedAdjointPerturbation_isLittleO_stagewiseLocal
      x d ZAt WStar xStar hShift hZAt_continuousAt hStepBigO hIterateBigO
  have hProjectionMismatchVector :
      (fun k ↦
        ‖(ZAt (x (k + 1)) - ZAt xStar) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    currentReducedProjectionMismatchVector_isLittleO_stagewiseLocal
      problem x d B ZAt xStar h_stepDef hZAt_isometry hShift hZAt_continuousAt
      hStepBigO hIterateBigO
  have hTStarRemainderBigO :
      (fun k ↦
        ‖TStar
            (d (k + 1) -
              ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖) =O[atTop]
        (fun k ↦
          ‖d (k + 1) -
              ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) := by
    -- The fixed operator `TStar = Z(x*)ᵀ W(x*, λ*)` only contributes its operator norm.
    refine Asymptotics.IsBigO.of_bound ‖TStar‖ ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    simpa [TStar, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      TStar.le_opNorm
        (d (k + 1) -
          ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1))))
  have hTStarProjectionBigO :
      (fun k ↦
        ‖TStar
            ((ZAt (x (k + 1)) - ZAt xStar) ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖) =O[atTop]
        (fun k ↦
          ‖(ZAt (x (k + 1)) - ZAt xStar) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) := by
    -- The same fixed operator preserves the projection-mismatch little-`o` estimate.
    refine Asymptotics.IsBigO.of_bound ‖TStar‖ ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    simpa [TStar, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      TStar.le_opNorm
        ((ZAt (x (k + 1)) - ZAt xStar) ((ZAt (x (k + 1))).adjoint (d (k + 1))))
  have hFixedRemainder :
      (fun k ↦
        ‖TStar
            (d (k + 1) -
              ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ := by
    -- The orthogonal remainder is already little-`o`; `TStar` only records it in the fixed
    -- reduced `WStar` coordinate.
    exact hTStarRemainderBigO.trans_isLittleO hConstraintRemainderSmall
  have hProjectionMismatch :
      (fun k ↦
        ‖TStar
            ((ZAt (x (k + 1)) - ZAt xStar) ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ := by
    -- Transport the owner mismatch through the same fixed bounded operator.
    exact hTStarProjectionBigO.trans_isLittleO hProjectionMismatchVector
  -- Route correction: split the former monolithic first-coordinate proof into four normalized
  -- perturbation terms so each asymptotic estimate spends a fresh declaration budget.
  exact
    hAdjointPerturbation.add
      (hFixedRemainder.add (hProjectionMismatch.add hShiftedFixedOutput))

/-- Helper for Chapter12 Theorem 12.8.1: once the four perturbation coordinates from
`(12.8.30)` are little-`o`, the concrete current reduced `WStar` step defect is little-`o` as
well. -/
lemma currentReducedWStarConcreteStep_isLittleO_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (hShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hConstraintRemainderSmall :
      (fun k ↦
        ‖d (k + 1) -
            ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖)
    (hShiftedModelError :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
            ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖) :
    (fun k ↦
      ‖(ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
          B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let ZStar : Reduced →L[ℝ] Point := ZAt xStar
  let TStar : Point →L[ℝ] Reduced := ZStar.adjoint.comp WStar
  let concreteSum : ℕ → ℝ := fun k ↦
    ‖(((ZAt (x (k + 1))).adjoint - ZStar.adjoint) (WStar (d (k + 1))))‖ +
      (‖TStar
          (d (k + 1) -
            ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖ +
        (‖TStar
            ((ZAt (x (k + 1)) - ZStar) ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖ +
          ‖((B (k + 1) - ZStar.adjoint.comp (WStar.comp ZStar))
              ((ZAt (x (k + 1))).adjoint (d (k + 1))))‖))
  have hConcreteSum :
      concreteSum =o[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- First normalize the four perturbation families to the common denominator
    -- `‖x k - xStar‖`.
    simpa [concreteSum, ZStar, TStar] using
      currentReducedWStarPerturbationSum_isLittleO_stagewiseLocal
        problem x d B ZAt WStar xStar h_stepDef hZAt_isometry hShift hZAt_continuousAt
        hStepBigO hIterateBigO hConstraintRemainderSmall hShiftedModelError
  have hConcreteStepBigO :
      (fun k ↦
        ‖(ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
            B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =O[atTop] concreteSum := by
    refine Asymptotics.IsBigO.of_bound' <| Filter.Eventually.of_forall ?_
    intro k
    let Zk : Reduced →L[ℝ] Point := ZAt (x (k + 1))
    let zk : Reduced := Zk.adjoint (d (k + 1))
    let rk : Point := d (k + 1) - Zk zk
    let deltaZ : Reduced →L[ℝ] Point := Zk - ZStar
    let reducedModelMismatch : Reduced := (B (k + 1) - ZStar.adjoint.comp (WStar.comp ZStar)) zk
    have hPoint :
        ‖(ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
            B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖ ≤
          concreteSum k := by
      -- Spend the pointwise four-term source inequality only after the perturbation sum has
      -- been normalized as a separate asymptotic object.
      dsimp [concreteSum, TStar, Zk, zk, rk, deltaZ, reducedModelMismatch]
      exact currentReducedWStarConcreteStep_le WStar (B (k + 1)) ZStar Zk (d (k + 1))
    have hConcreteSumNonneg : 0 ≤ concreteSum k := by
      dsimp [concreteSum]
      repeat' apply add_nonneg
      · exact norm_nonneg _
      · exact norm_nonneg _
      · exact norm_nonneg _
      · exact norm_nonneg _
    have hConcreteSumNorm :
        ‖concreteSum k‖ = concreteSum k := by
      rw [Real.norm_eq_abs, abs_of_nonneg hConcreteSumNonneg]
    have hConcreteStepNonneg :
        0 ≤
          ‖(ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
              B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖ := by
      exact norm_nonneg _
    simpa [Real.norm_eq_abs, abs_of_nonneg hConcreteStepNonneg, hConcreteSumNorm] using hPoint
  exact hConcreteStepBigO.trans_isLittleO hConcreteSum

/-- Helper for Chapter12 Theorem 12.8.1: once the shifted model error, shifted reduced-gradient
residual, shifted iterate-error bound, and orthogonal remainder estimate are available, the
current reduced `WStar` coordinate is little-`o` of the iterate error. -/
lemma currentReducedWStarCoordinate_isLittleO_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hShift : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hConstraintRemainderSmall :
      (fun k ↦
        ‖d (k + 1) -
            ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖)
    (hShiftedModelError :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
            ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖)
    (hReducedGradientResidual :
      (fun k ↦
        ‖(ZAt (x (k + 1))).adjoint
            (gradient problem.objective (x (k + 1)) -
              Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
              WStar (x (k + 1) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦ ‖(ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  let firstCoordinateSum : ℕ → ℝ := fun k ↦
    ‖(ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
        B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖ +
      ‖(ZAt (x (k + 1))).adjoint
          (gradient problem.objective (x (k + 1)) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
            WStar (x (k + 1) - xStar))‖
  have hConcreteStep :
      (fun k ↦
        ‖(ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
            B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    currentReducedWStarConcreteStep_isLittleO_stagewiseLocal
      problem x d B ZAt WStar xStar h_stepDef hZAt_isometry hShift hZAt_continuousAt
      hStepBigO hIterateBigO hConstraintRemainderSmall hShiftedModelError
  have hFirstCoordinateSum :
      firstCoordinateSum =o[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- Combine the concrete-step estimate with the already normalized reduced-gradient
    -- residual.
    simpa [firstCoordinateSum] using hConcreteStep.add hReducedGradientResidual
  have hFirstCoordinateBigO :
      (fun k ↦ ‖(ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar))‖) =O[atTop]
        firstCoordinateSum := by
    refine Asymptotics.IsBigO.of_bound' <| Filter.Eventually.of_forall ?_
    intro k
    have hDecomp :=
      currentReducedWStarCoordinate_decomposition_stagewiseLocal
        problem x d B ZAt WStar xStar lambdaStar h_stepDef h_update k
    have hPoint :
        ‖(ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar))‖ ≤
          firstCoordinateSum k := by
      -- The exact source decomposition leaves only the concrete-step defect and the shifted
      -- reduced-gradient residual.
      calc
        ‖(ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar))‖ =
            ‖((ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
                  B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))) -
                (ZAt (x (k + 1))).adjoint
                  (gradient problem.objective (x (k + 1)) -
                    Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1)))
                      lambdaStar -
                    WStar (x (k + 1) - xStar))‖ := by
              rw [hDecomp]
        _ ≤
            ‖(ZAt (x (k + 1))).adjoint (WStar (d (k + 1))) -
                B (k + 1) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖ +
              ‖(ZAt (x (k + 1))).adjoint
                  (gradient problem.objective (x (k + 1)) -
                    Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1)))
                      lambdaStar -
                    WStar (x (k + 1) - xStar))‖ := by
              exact norm_sub_le _ _
        _ = firstCoordinateSum k := by
              simp [firstCoordinateSum]
    have hFirstCoordinateSumNonneg : 0 ≤ firstCoordinateSum k := by
      dsimp [firstCoordinateSum]
      exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hPoint' :
        ‖(ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar))‖ ≤ |firstCoordinateSum k| := by
      rwa [abs_of_nonneg hFirstCoordinateSumNonneg]
    simpa [Real.norm_eq_abs] using hPoint'
  exact hFirstCoordinateBigO.trans_isLittleO hFirstCoordinateSum

/-- Helper for Chapter12 Theorem 12.8.1: the remaining current-owner frontier is to prove the
source-faithful current reduced `WStar` coordinate estimate together with the tail coercive lower
bound for the current `WStar`/constraint pair. -/
lemma currentReducedWStarData_stagewiseLocal
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hZAt_xStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (_hZAt_xStar_isometry : Isometry (ZAt xStar))
    (hSosc :
      problem.toStandardPenaltyProblem.SqpSecondOrderSufficientCondition xStar lambdaStar)
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap))
    (hWStar :
      WStar = problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hShiftedModelError :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
            ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖)
    (hReducedGradientResidual :
      (fun k ↦
        ‖(ZAt (x (k + 1))).adjoint
            (gradient problem.objective (x (k + 1)) -
              Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
              WStar (x (k + 1) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    ((fun k ↦ ‖(ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) ∧
      (∃ η > 0, ∀ᶠ k in atTop, ∀ p : Point,
        η * ‖p‖ ≤
          ‖WithLp.toLp 2
              (((ZAt (x (k + 1))).adjoint (WStar p),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  p)))‖) := by
  -- Fix the stale arbitrary-owner helper shape before attacking the remaining current-owner
  -- transport and lower-bound frontier.
  -- Route correction: the stale fixed-owner endgame has been removed. The remaining source-faithful
  -- work is exactly the current-owner estimate `(12.8.30)`-`(12.8.31)` together with the tail
  -- coercive lower bound for the current `WStar`/constraint pair. These two jobs are now split
  -- into the remaining first-coordinate bridge and the dedicated coercive lower-bound helper.
  have hLower :
      ∃ η > 0, ∀ᶠ k in atTop, ∀ p : Point,
        η * ‖p‖ ≤
          ‖WithLp.toLp 2
              (((ZAt (x (k + 1))).adjoint
                  (problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar p),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  p)))‖ :=
    by
      simpa [hWStar] using
        currentReducedWStarConstraintPair_hasLowerBound_eventuallyAt
          problem x ZAt xStar lambdaStar
          hConstraintContDiffAt hx hZAt_continuousAt hZAt_xStar_reducedNullMap hSosc
  have hShift :
      Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    -- Shift the convergent iterate sequence once so every current-owner tail estimate is sampled
    -- at the same stage.
    exact hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hIterateBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    iterateError_succ_isBigO_iterateError_of_stepNorm_isBigO x d xStar h_update hStepBigO
  have hConstraintNextSmall :
      (fun k ↦ ‖problem.constraintVector (x (k + 1))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    constraintVectorNext_isLittleO_iterateError_stagewiseLocal
      problem x d B ZAt xStar hConstraintContDiffAt h_stepDef h_update hx hStepBigO
  have hConstraintRemainderSmall :
      (fun k ↦
        ‖d (k + 1) -
            ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ := by
    let matrixToCLM :
        Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Multiplier →L[ℝ] Point :=
      ((Matrix.toEuclideanLin :
          Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Multiplier →ₗ[ℝ] Point))).trans
        LinearMap.toContinuousLinearMap
    let A : Point → Multiplier →L[ℝ] Point := fun y ↦
      matrixToCLM (problem.constraintGradientMatrix y)
    have hMatrixToCLMCont : Continuous matrixToCLM :=
      matrixToCLM.continuous_of_finiteDimensional
    have hAcont : ContinuousAt A xStar := by
      -- Repackage continuity of the Jacobian matrix as continuity of the current continuous
      -- linear map before invoking the uniform lower-bound owner.
      exact
        hMatrixToCLMCont.continuousAt.comp
          (constraintGradientMatrix_continuousAtOfContDiffAt
            problem xStar hConstraintContDiffAt)
    have hAstar : secondOrderCorrectionJacobianHasFullColumnRankAt A xStar := by
      intro y1 y2 hEq
      exact h_fullColumnRank hEq
    rcases eventually_uniform_jacobian_norm_lower_bound
        (fun k ↦ x (k + 1)) xStar A hShift hAcont hAstar with
      ⟨γ, hγ_pos, K, hγ⟩
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hConstraintBound :
        ∀ᶠ k in atTop, ‖problem.constraintVector (x (k + 1))‖ ≤ (c * γ) * ‖x k - xStar‖ := by
      filter_upwards [hConstraintNextSmall.bound (c := c * γ) (mul_pos hc hγ_pos)] with k hk
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (mul_nonneg hc.le hγ_pos.le) (norm_nonneg _))] using hk
    filter_upwards [Filter.eventually_atTop.2 ⟨K, fun k hk ↦ hγ hk⟩, hConstraintBound] with
        k hkLower hkConstraint
    let Ak : Multiplier →L[ℝ] Point := A (x (k + 1))
    let Ksub : Submodule ℝ Point := Ak.adjoint.ker
    have hOrth :
        γ * ‖d (k + 1) -
              ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖ ≤
          ‖Ak.adjoint (d (k + 1))‖ := by
      have hProj :
          ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1))) =
            Ksub.starProjection (d (k + 1)) := by
        simpa [Ak, A, matrixToCLM, Ksub] using
          reducedNullMap_apply_adjoint_eq_starProjection
            Ak
            (ZAt (x (k + 1)))
            ((h_stepDef (k + 1)).reducedNullMap)
            (hZAt_isometry (k + 1))
            (d (k + 1))
      calc
        γ * ‖d (k + 1) -
              ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖
            = γ * ‖d (k + 1) - Ksub.starProjection (d (k + 1))‖ := by rw [hProj]
        _ ≤ ‖Ak.adjoint (d (k + 1))‖ := by
              simpa [Ak, A, matrixToCLM, Ksub] using
                adjointControls_kernelOrthogonalComponent Ak hγ_pos hkLower (d (k + 1))
    have hkConstraint' :
        ‖Ak.adjoint (d (k + 1))‖ ≤ (c * γ) * ‖x k - xStar‖ := by
      simpa [Ak, A, matrixToCLM, (h_stepDef (k + 1)).constraint_eq] using hkConstraint
    have hFinal :
        ‖d (k + 1) -
            ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖ ≤
          c * ‖x k - xStar‖ := by
      have hNonneg :
          0 ≤ ‖d (k + 1) -
              ZAt (x (k + 1)) ((ZAt (x (k + 1))).adjoint (d (k + 1)))‖ := norm_nonneg _
      have hErrNonneg : 0 ≤ ‖x k - xStar‖ := norm_nonneg _
      nlinarith [hOrth, hkConstraint', hγ_pos, hNonneg, hErrNonneg]
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hFinal
  have hFirst :
      (fun k ↦ ‖(ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    currentReducedWStarCoordinate_isLittleO_stagewiseLocal
      problem x d B ZAt WStar xStar lambdaStar
      h_stepDef hZAt_isometry h_update hShift hZAt_continuousAt hStepBigO hIterateBigO
      hConstraintRemainderSmall hShiftedModelError hReducedGradientResidual
  refine ⟨hFirst, ?_⟩
  -- The second coordinate is already handled by the stable tail coercive lower-bound helper.
  simpa [hWStar] using hLower

/-- Helper for Chapter12 Theorem 12.8.1: a fixed-`A(xStar)ᵀ` next-error estimate upgrades to the
current Jacobian-adjoint coordinate by continuity of the Jacobian field at `xStar`. -/
lemma constraintGradientAdjoint_nextError_isLittleO_of_fixedCoordinate
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (xStar : Point)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hFixed :
      (fun k ↦
        ‖(Matrix.toEuclideanLin
            (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦
      ‖(((Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
          (x (k + 2) - xStar))‖) =o[atTop]
      fun k ↦ ‖x k - xStar‖ := by
  exact
    constraintGradientAdjoint_nextError_isLittleO_of_fixedCoordinateAt
      problem x d xStar hConstraintContDiffAt h_update hx hStepBigO hFixed

/-- Helper for Chapter12 Theorem 12.8.1: once the shifted model-error, shifted reduced-gradient
residual, and current Jacobian-adjoint next-error estimates are available, the remaining
current-owner endgame is to prove the current reduced `WStar` coordinate together with a tail
coercive lower bound, then convert that stagewise pair estimate to the ambient two-step
next-error estimate. -/
lemma ambientTwoStepError_isLittleO_of_stagewiseReducedWStarData
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hConstraintContDiffAt : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (hSosc :
      problem.toStandardPenaltyProblem.SqpSecondOrderSufficientCondition xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hZAt_xStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (hZAt_xStar_isometry : Isometry (ZAt xStar))
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap))
    (hWStar :
      WStar = problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar)
    (hStepBigO : (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖)
    (hShiftedModelError :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp (WStar.comp (ZAt xStar)))
            ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖)
    (hReducedGradientResidual :
      (fun k ↦
        ‖(ZAt (x (k + 1))).adjoint
            (gradient problem.objective (x (k + 1)) -
              Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
              WStar (x (k + 1) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖)
    (hFixedConstraintNext :
      (fun k ↦
        ‖(Matrix.toEuclideanLin
            (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦ ‖x (k + 2) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
  obtain ⟨hFirst, hLower⟩ :=
    currentReducedWStarData_stagewiseLocal
      problem x d B ZAt WStar xStar lambdaStar
      hConstraintContDiffAt h_stepDef hZAt_isometry h_update hx hZAt_continuousAt
      hZAt_xStar_reducedNullMap hZAt_xStar_isometry hSosc h_fullColumnRank
      hWStar hStepBigO hShiftedModelError hReducedGradientResidual
  have hSecond :
      (fun k ↦
        ‖(((Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
            (x (k + 2) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    constraintGradientAdjoint_nextError_isLittleO_of_fixedCoordinate
      problem x d xStar hConstraintContDiffAt h_update hx hStepBigO hFixedConstraintNext
  exact
    ambientTwoStepError_isLittleO_of_stagewiseBounds
      problem x ZAt WStar xStar hFirst hSecond hLower

/-- Helper for Chapter12 Theorem 12.8.1: a tail-uniform lower bound for the source-faithful
stagewise `WStar` reduced-KKT pair induced by `x ↦ ZAt x` converts that pair's little-`o`
estimate into the ambient two-step iterate-error little-`o` estimate. -/
lemma ambientTwoStepError_isLittleO_of_stagewiseReducedWStarConstraintPairAt
    (problem : EqualityConstrainedProblem n m)
    (x : ℕ → Point)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (WStar : Point →L[ℝ] Point)
    (xStar : Point)
    (hLower :
      ∃ η > 0, ∀ᶠ k in atTop, ∀ p : Point,
        η * ‖p‖ ≤
          ‖WithLp.toLp 2
              (((ZAt (x (k + 1))).adjoint (WStar p),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  p)))‖)
    (hPair :
      (fun k ↦
        ‖WithLp.toLp 2
            (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
              (((Matrix.toEuclideanLin
                    (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                (x (k + 2) - xStar))))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖) :
    (fun k ↦ ‖x (k + 2) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
  obtain ⟨η, hη_pos, hLowerTail⟩ := hLower
  have hAmbientBigO :
      (fun k ↦ ‖x (k + 2) - xStar‖) =O[atTop]
        (fun k ↦
          ‖WithLp.toLp 2
              (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  (x (k + 2) - xStar))))‖) := by
    refine IsBigO.of_bound η⁻¹ ?_
    filter_upwards [hLowerTail] with k hk
    have hScaled :
        η * ‖x (k + 2) - xStar‖ ≤
          ‖WithLp.toLp 2
              (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                  (x (k + 2) - xStar))))‖ :=
      hk (x (k + 2) - xStar)
    have hDiv :
        ‖x (k + 2) - xStar‖ ≤
          η⁻¹ *
            ‖WithLp.toLp 2
                (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                  (((Matrix.toEuclideanLin
                        (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                    (x (k + 2) - xStar))))‖ := by
      calc
        ‖x (k + 2) - xStar‖ = η⁻¹ * (η * ‖x (k + 2) - xStar‖) := by
          field_simp [hη_pos.ne', mul_assoc]
        _ ≤
            η⁻¹ *
              ‖WithLp.toLp 2
                  (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                    (((Matrix.toEuclideanLin
                          (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                      (x (k + 2) - xStar))))‖ := by
                gcongr
    have hRightNonneg :
        0 ≤
          η⁻¹ *
            ‖WithLp.toLp 2
                (((ZAt (x (k + 1))).adjoint (WStar (x (k + 2) - xStar)),
                  (((Matrix.toEuclideanLin
                        (problem.constraintGradientMatrix (x (k + 1)))).toContinuousLinearMap).adjoint
                    (x (k + 2) - xStar))))‖ := by
      positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hRightNonneg] using hDiv
  -- Spend the tail coercive estimate only after the stagewise pair itself is little-`o`.
  exact hAmbientBigO.trans_isLittleO hPair

-- Chapter12 Theorem 12.8.1 source setup:
-- `d_k` is the reduced-Hessian step from `(12.8.26)`, `x_(k + 1) = x_k + d_k`, the model
-- error in `(12.8.27)` is represented by the denominator-safe little-`o` assumption below with
-- fixed star operator `Z(x*)ᵀ W(x*, λ*) Z(x*)` and stagewise reduced coordinate `Z_kᵀ d_k`, the
-- reduced-null-space owner `x ↦ ZAt x` is continuous at `xStar`, and the source estimates
-- `(12.8.29)`-`(12.8.38)` should lead to the two-step ratio `(12.8.28)`.
/-- Chapter12 Theorem 12.8.1: the source estimates `(12.8.29)`-`(12.8.38)` imply the
two-step tail ratio `‖x (k + 2) - xStar‖ / ‖x k - xStar‖ ⟶ 0` when the reduced-null-space
construction `x ↦ ZAt x` is coherent at `xStar`. -/
theorem twoStepErrorRatio_tendsto_zero_of_reducedHessianSetup
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hZAt_xStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (hZAt_xStar_isometry : Isometry (ZAt xStar))
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap))
    (hB_invertible : ∀ k : ℕ, (B k).IsInvertible)
    (h_inverse_bounded : ∃ C > 0, ∀ k : ℕ, ‖(B k).inverse‖ ≤ C)
    (h_modelErrorIsLittleO :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp
              ((problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar).comp
                (ZAt xStar))) ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖) :
    Tendsto (fun k ↦ ‖x (k + 2) - xStar‖ / ‖x k - xStar‖) atTop (nhds (0 : ℝ)) := by
  let WStar : Point →L[ℝ] Point :=
    problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar
  have hKKT :
      problem.IsKKTPoint xStar lambdaStar :=
    kktPoint_of_secondOrderSufficientCondition problem xStar lambdaStar hSecondOrderSufficient
  have hSosc :
      problem.toStandardPenaltyProblem.SqpSecondOrderSufficientCondition xStar lambdaStar :=
    sqpSecondOrderSufficientCondition_of_secondOrderSufficientCondition
      problem xStar lambdaStar hSecondOrderSufficient
  have hStepBigO :
      (fun k ↦ ‖d k‖) =O[atTop] fun k ↦ ‖x k - xStar‖ :=
    reducedHessianStep_norm_isBigO_iterateError_stagewiseLocal
      problem x d B (fun k ↦ ZAt (x k)) xStar lambdaStar
      hSecondOrderSufficient.objective_contDiffAt
      hSecondOrderSufficient.constraint_contDiffAt
      hKKT h_stepDef hZAt_isometry hx h_fullColumnRank hB_invertible h_inverse_bounded
  have hGradientResidual :
      (fun k ↦
        ‖(ZAt (x (k + 1))).adjoint
            (gradient problem.objective (x (k + 1)) -
              Matrix.toEuclideanLin (problem.constraintGradientMatrix (x (k + 1))) lambdaStar -
              WStar (x (k + 1) - xStar))‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    reducedGradientResidualCoordinate_isLittleO_iterateError
      problem x d B ZAt xStar lambdaStar h_stepDef hZAt_isometry
      (shiftedLagrangianGradientResidual_isLittleO_iterateError_stagewiseLocal
        problem x d xStar lambdaStar
        hSecondOrderSufficient.objective_contDiffAt
        hSecondOrderSufficient.constraint_contDiffAt
        hKKT h_update hx hStepBigO)
  have hFixedConstraintNext :
      (fun k ↦
        ‖(Matrix.toEuclideanLin
            (problem.constraintGradientMatrix xStar)).adjoint
            (x (k + 2) - xStar)‖) =o[atTop]
        fun k ↦ ‖x k - xStar‖ :=
    constraintGradientAdjoint_fixedNextError_isLittleO_stagewiseLocal
      problem x d B (fun k ↦ ZAt (x k)) xStar lambdaStar
      hSecondOrderSufficient.constraint_contDiffAt
      hKKT h_stepDef h_update hx hStepBigO
  have hAmbient :
      (fun k ↦ ‖x (k + 2) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ :=
    ambientTwoStepError_isLittleO_of_stagewiseReducedWStarData
      problem x d B ZAt WStar xStar lambdaStar
      hSecondOrderSufficient.constraint_contDiffAt
      hSosc h_stepDef hZAt_isometry h_update hx hZAt_continuousAt
      hZAt_xStar_reducedNullMap hZAt_xStar_isometry h_fullColumnRank rfl hStepBigO
      h_modelErrorIsLittleO hGradientResidual hFixedConstraintNext
  have hzero :
      ∀ᶠ k in atTop, x k = xStar → x (k + 2) = xStar := by
    refine Filter.Eventually.of_forall ?_
    intro k hxk
    -- If one iterate already equals the KKT point, the reduced-Hessian step equations force the
    -- next two updates to vanish as well.
    have hkStepZero :
        d k = 0 :=
      reducedHessianStep_eq_zero_of_iterate_eq_root_stagewiseLocal
        problem x d B (fun k ↦ ZAt (x k)) xStar lambdaStar
        hSecondOrderSufficient.objective_contDiffAt
        hSecondOrderSufficient.constraint_contDiffAt
        hKKT h_stepDef hZAt_isometry hB_invertible hxk
    have hxk1 : x (k + 1) = xStar := by
      simp [h_update k, hkStepZero, hxk]
    have hk1StepZero :
        d (k + 1) = 0 :=
      reducedHessianStep_eq_zero_of_iterate_eq_root_stagewiseLocal
        problem x d B (fun k ↦ ZAt (x k)) xStar lambdaStar
        hSecondOrderSufficient.objective_contDiffAt
        hSecondOrderSufficient.constraint_contDiffAt
        hKKT h_stepDef hZAt_isometry hB_invertible hxk1
    simp [h_update (k + 1), hk1StepZero, hxk1]
  exact (twoStepErrorRatio_tendsto_zero_iff_isLittleO x xStar hzero).2 hAmbient

namespace HasSuperlinearlyConvergentStep
/-- Companion reformulation of Chapter12 Theorem 12.8.1: under the
reduced-Hessian step equations, the canonical second-order sufficient condition at `xStar`,
the bounded-inverse hypothesis on `B_k`, and the source model-error assumption `(12.8.27)` for
the source-faithful reduced-null-space owner `x ↦ ZAt x` together with its coherence at `xStar`,
the two-step displacement owner
converges superlinearly. -/
theorem of_reducedHessianErrorRatio_tendsto_zero
    (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hZAt_xStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (hZAt_xStar_isometry : Isometry (ZAt xStar))
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap))
    (hB_invertible : ∀ k : ℕ, (B k).IsInvertible)
    (h_inverse_bounded : ∃ C > 0, ∀ k : ℕ, ‖(B k).inverse‖ ≤ C)
    (h_modelErrorIsLittleO :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp
              ((problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar).comp
                (ZAt xStar))) ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖) :
    HasSuperlinearlyConvergentStep x (twoStepDisplacement x) xStar := by
  have hRatio :
      Tendsto (fun k ↦ ‖x (k + 2) - xStar‖ / ‖x k - xStar‖) atTop (nhds (0 : ℝ)) :=
    twoStepErrorRatio_tendsto_zero_of_reducedHessianSetup
      problem x d B ZAt xStar lambdaStar
      hSecondOrderSufficient h_stepDef hZAt_isometry h_update hx hZAt_continuousAt
      hZAt_xStar_reducedNullMap hZAt_xStar_isometry h_fullColumnRank hB_invertible
      h_inverse_bounded h_modelErrorIsLittleO
  have hKKT :
      problem.IsKKTPoint xStar lambdaStar :=
    kktPoint_of_secondOrderSufficientCondition problem xStar lambdaStar hSecondOrderSufficient
  have hzero :
      ∀ᶠ k in atTop, x k = xStar → x (k + 2) = xStar := by
    refine Filter.Eventually.of_forall ?_
    intro k hxk
    -- Reuse the same denominator-zero compatibility as in the ratio theorem.
    have hkStepZero :
        d k = 0 :=
      reducedHessianStep_eq_zero_of_iterate_eq_root_stagewiseLocal
        problem x d B (fun k ↦ ZAt (x k)) xStar lambdaStar
        hSecondOrderSufficient.objective_contDiffAt
        hSecondOrderSufficient.constraint_contDiffAt
        hKKT h_stepDef hZAt_isometry hB_invertible hxk
    have hxk1 : x (k + 1) = xStar := by
      simp [h_update k, hkStepZero, hxk]
    have hk1StepZero :
        d (k + 1) = 0 :=
      reducedHessianStep_eq_zero_of_iterate_eq_root_stagewiseLocal
        problem x d B (fun k ↦ ZAt (x k)) xStar lambdaStar
        hSecondOrderSufficient.objective_contDiffAt
        hSecondOrderSufficient.constraint_contDiffAt
        hKKT h_stepDef hZAt_isometry hB_invertible hxk1
    simp [h_update (k + 1), hk1StepZero, hxk1]
  have hzeroStep :
      ∀ᶠ k in atTop, x k = xStar → x k + twoStepDisplacement x k = xStar := by
    filter_upwards [hzero] with k hk hxk
    simpa [twoStepDisplacement_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hk hxk
  have hLittleO :
      (fun k ↦ ‖x (k + 2) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ :=
    (twoStepErrorRatio_tendsto_zero_iff_isLittleO x xStar hzero).1 hRatio
  have hLittleOStep :
      (fun k ↦ ‖x k + twoStepDisplacement x k - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
    refine hLittleO.congr' ?_ (EventuallyEq.refl _ _)
    exact Filter.Eventually.of_forall fun k ↦ by
      simp [twoStepDisplacement_apply, sub_eq_add_neg]
  -- Convert the ratio theorem to the canonical Chapter 1 superlinear-step owner.
  exact
    (hasSuperlinearlyConvergentStep_iff_isLittleO x (twoStepDisplacement x) xStar hzeroStep).2
      hLittleOStep

end HasSuperlinearlyConvergentStep

end
