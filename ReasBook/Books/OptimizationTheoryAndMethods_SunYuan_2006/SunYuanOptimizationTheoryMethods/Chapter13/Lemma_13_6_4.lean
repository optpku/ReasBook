/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_6_1
import ReasLib.Optimization.Algorithms.TrustRegion.LinearComparison
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.Rank
import SunYuanOptimizationTheoryMethods.Chapter01.Exercise_1_5
import SunYuanOptimizationTheoryMethods.Chapter13.Assumption_13_6_2
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_3.Section13325
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_1.Subproblem
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_4.StageQuantities
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

section

variable {m n : ℕ}

-- Local declaration justification (source-local notation): these aliases abbreviate the fixed
-- stage carrier types determined by the current item's section parameters and keep the theorem
-- statement readable without introducing new public owner notation for one-off local type names.
local notation "Point" => EuclideanSpace ℝ (Fin n)
-- Local declaration justification (source-local notation): the constraint vectors all live in the
-- same `m`-dimensional Euclidean carrier throughout this single source-facing theorem.
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)
-- Local declaration justification (source-local notation): the multiplier vectors share the same
-- local `m`-dimensional carrier and do not justify a separate exported notation owner.
local notation "Multiplier" => EuclideanSpace ℝ (Fin m)
-- Local declaration justification (source-local notation): this alias names the Jacobian matrix
-- shape fixed by the local stage dimensions `m` and `n` for this theorem only.
local notation "Jacobian" => Matrix (Fin n) (Fin m) ℝ
-- Local declaration justification (source-local notation): this alias names the square Hessian
-- approximation type attached to the local stage dimension `n` and remains purely item-local.
local notation "HessianApproximation" => Matrix (Fin n) (Fin n) ℝ

open scoped PowellYuan1364

-- Domain sampling for this refine pass:
-- * primary domain: Chapter 13 Powell-Yuan trust-region stage data on the canonical Euclidean
--   `ℓ2` surface;
-- * sampled owner declarations:
--   `Matrix.pseudoinverse` / `A⁺`,
--   `powellYuanSection13325`,
--   `powellYuanConstraintResidualDecreaseLowerBound`,
--   `IsCdtSolution`,
--   `powellYuanPredictedReduction`,
--   `powellYuanUniformProductBound`;
-- * best owner abstraction: this lemma is the source-facing owner for the explicit Powell-Yuan
--   projector `P̄ = I - A A⁺`, while reusing the canonical pseudoinverse owner `A⁺` together
--   with the source-facing Section 13.3 branch owner `powellYuanSection13325` and the
--   Chapter 13 CDT/algorithm owners for the Step-2 solution predicate, predicted reduction,
--   hat direction, and sequence-level uniform bounds;
--   the later method-level projector in `Theorem_13_6_8` is a bridge/view that specializes to
--   the canonical pseudoinverse `A_k⁺ = (A_k)⁺`.
-- Primitive data vs derived API:
-- * primitive data reused here from the item-local foundation module:
--   `powellYuanProjector`, `powellYuanBarGradient`,
--   `powellYuanProjectedBarGradient`, and `powellYuanReducedTrustRegionRadius`;
-- * derived API reused from upstream: `cdtConstraintResidual`, `cdtObjective`, `IsCdtSolution`,
--   `powellYuanSection13325`, `powellYuanConstraintResidualDecreaseLowerBound`,
--   `powellYuanHatDirection`,
--   `powellYuanSigmaUpdateDenominator`,
--   `powellYuanPredictedReduction`, `powellYuanMultiplierVariationBound`, and
--   `powellYuanUniformProductBound`.

/-- Helper for Chapter13 Lemma 13.6.4: changing the `DecidableEq` witness does not change a
Euclidean basis vector. -/
private lemma euclideanSingle_eq_of_decidableEq
    {ι : Type} (d₁ d₂ : DecidableEq ι) (j : ι) (c : ℝ) :
    @EuclideanSpace.single ι ℝ _ d₁ j c = @EuclideanSpace.single ι ℝ _ d₂ j c := by
  -- Compare both point-mass vectors coordinatewise.
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- Helper for Chapter13 Lemma 13.6.4: each entry of `A⁺` is the corresponding coordinate of the
projected-preimage description of the real pseudoinverse. -/
private lemma realPseudoinverseEntry_eq_projectedPreimageCoord
    (A : Jacobian) (i : Fin m) (j : Fin n) :
    A⁺ i j =
      ((((LinearMap.kerComplementEquivRange A.toEuclideanLin
          (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (A.toEuclideanLin.range.orthogonalProjectionOnto
            (EuclideanSpace.single j (1 : ℝ))) : (A.toEuclideanLin).kerᗮ) :
          ConstraintPoint) i) := by
  -- Unfold the pseudoinverse once and match the coordinate formula on the standard basis.
  classical
  simp only [Matrix.pseudoinverse]
  rw [euclideanSingle_eq_of_decidableEq _ _ j (1 : ℝ)]
  rfl

/-- Helper for Chapter13 Lemma 13.6.4: `Matrix.pseudoinverseMulVec A b` is the least-norm
preimage of the orthogonal projection of `b` onto `A.toEuclideanLin.range`. -/
private lemma realPseudoinverseMulVec_eq_projectedPreimage
    (A : Jacobian) (b : Point) :
    Matrix.pseudoinverseMulVec A b =
      ((((LinearMap.kerComplementEquivRange A.toEuclideanLin
          (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (A.toEuclideanLin.range.orthogonalProjectionOnto b) :
          (A.toEuclideanLin).kerᗮ) : ConstraintPoint)) := by
  let F : Point →ₗ[ℝ] ConstraintPoint := (A⁺).toEuclideanLin
  let G : Point →ₗ[ℝ] ConstraintPoint :=
    ((A.toEuclideanLin).kerᗮ).subtype ∘ₗ
      ((LinearMap.kerComplementEquivRange A.toEuclideanLin
        (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm.toLinearMap ∘ₗ
        A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap)
  have hsingle :
      ∀ j : Fin n, F (EuclideanSpace.single j (1 : ℝ)) = G (EuclideanSpace.single j (1 : ℝ)) := by
    intro j
    ext i
    -- Compare the two linear maps on each standard basis vector.
    calc
      F (EuclideanSpace.single j (1 : ℝ)) i = A⁺ i j := by
        simp [F, Matrix.toLpLin_apply, Matrix.mulVec_single,
          PiLp.toLp_apply]
      _ =
          ((((LinearMap.kerComplementEquivRange A.toEuclideanLin
              (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
              (A.toEuclideanLin.range.orthogonalProjectionOnto
                (EuclideanSpace.single j (1 : ℝ))) : (A.toEuclideanLin).kerᗮ) :
              ConstraintPoint) i) :=
        realPseudoinverseEntry_eq_projectedPreimageCoord A i j
      _ = G (EuclideanSpace.single j (1 : ℝ)) i := by
        simp [G]
  have hsum :
      ∀ x : Point, x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
    intro x
    ext k
    -- Expand the Euclidean vector against the standard basis.
    symm
    simp [Pi.single_apply]
  -- Since `F` and `G` are linear and agree on the standard basis, they agree everywhere.
  calc
    Matrix.pseudoinverseMulVec A b = F b := rfl
    _ = G b := by
      rw [hsum b]
      simp [F, G, hsingle, map_sum]
    _ =
        ((((LinearMap.kerComplementEquivRange A.toEuclideanLin
            (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (A.toEuclideanLin.range.orthogonalProjectionOnto b) :
            (A.toEuclideanLin).kerᗮ) : ConstraintPoint)) := by
      simp [G]

/-- Helper for Chapter13 Lemma 13.6.4: applying `A.toEuclideanLin` to the pseudoinverse image
recovers the orthogonal projection onto the range of `A`. -/
private lemma realToEuclideanLin_pseudoinverseMulVec
    (A : Jacobian) (b : Point) :
    A.toEuclideanLin (Matrix.pseudoinverseMulVec A b) =
      A.toEuclideanLin.range.orthogonalProjectionOnto b := by
  -- Rewrite to the projected-preimage model and apply the forward range equivalence.
  rw [realPseudoinverseMulVec_eq_projectedPreimage]
  exact congrArg Subtype.val
    ((LinearMap.kerComplementEquivRange A.toEuclideanLin
      (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).apply_symm_apply
      (A.toEuclideanLin.range.orthogonalProjectionOnto b))

/-- Helper for Chapter13 Lemma 13.6.4: full column rank forces `A.toEuclideanLin` to have
trivial kernel. -/
private lemma ker_toEuclideanLin_eq_bot_of_fullColumnRank
    (A : Jacobian) (hA : Matrix.rank A = m) :
    LinearMap.ker A.toEuclideanLin = ⊥ := by
  -- First convert full column rank into injectivity of the raw matrix action `A.mulVec`.
  have hNullity : Matrix.rank A + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = m := by
    simpa [Matrix.rank] using LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hKerFinrank : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by
    omega
  have hMulVecKerBot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hKerFinrank
  have hMulVecInj : Function.Injective A.mulVec := LinearMap.ker_eq_bot.mp hMulVecKerBot
  -- Then transport that injectivity through `Matrix.toEuclideanLin`.
  refine LinearMap.ker_eq_bot.2 ?_
  intro x y hxy
  have hxyMulVecZero : A *ᵥ WithLp.ofLp (x - y) = 0 := by
    have hxyMulVec :
        A *ᵥ WithLp.ofLp x = A *ᵥ WithLp.ofLp y := by
      apply WithLp.toLp_injective (p := (2 : ENNReal))
      simpa [Matrix.toLpLin_apply] using hxy
    simp [Matrix.mulVec_sub, hxyMulVec]
  have hxyUnderlyingZero : WithLp.ofLp (x - y) = 0 := by
    have hEq : A *ᵥ WithLp.ofLp (x - y) = A *ᵥ 0 := by
      simpa using hxyMulVecZero
    exact hMulVecInj hEq
  have hxyZero : x - y = 0 := by
    simpa using (WithLp.ofLp_eq_zero (p := (2 : ENNReal))).mp hxyUnderlyingZero
  exact sub_eq_zero.mp hxyZero

/-- Helper for Chapter13 Lemma 13.6.4: under full column rank, the canonical pseudoinverse is a
left inverse of `A.toEuclideanLin`. -/
private lemma pseudoinverseMulVec_apply_toEuclideanLin_eq_self_of_fullColumnRank
    (A : Jacobian) (hA : Matrix.rank A = m) (x : ConstraintPoint) :
    Matrix.pseudoinverseMulVec A (A.toEuclideanLin x) = x := by
  have hker : LinearMap.ker A.toEuclideanLin = ⊥ :=
    ker_toEuclideanLin_eq_bot_of_fullColumnRank A hA
  have hx_orth : x ∈ (A.toEuclideanLin).kerᗮ := by
    -- When the kernel is trivial, every vector lies in its orthogonal complement.
    simp [hker]
  -- Rewrite the pseudoinverse image to the chosen kernel-complement preimage.
  rw [realPseudoinverseMulVec_eq_projectedPreimage]
  have hproj :
      A.toEuclideanLin.range.orthogonalProjectionOnto (A.toEuclideanLin x) =
        ⟨A.toEuclideanLin x, ⟨x, rfl⟩⟩ := by
    -- The image `A x` already lies in the range, so projection fixes it.
    simpa using
      A.toEuclideanLin.range.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨A.toEuclideanLin x, ⟨x, rfl⟩⟩
  rw [hproj]
  apply LinearMap.ker_eq_bot.mp hker
  -- Both sides have the same image under `A.toEuclideanLin`, so injectivity closes the proof.
  exact congrArg Subtype.val
    ((LinearMap.kerComplementEquivRange A.toEuclideanLin
      (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).apply_symm_apply
      ⟨A.toEuclideanLin x, ⟨x, rfl⟩⟩)

/-- Helper for Chapter13 Lemma 13.6.4: full column rank gives the matrix identity
`A⁺ * A = 1` for the canonical pseudoinverse. -/
private lemma pseudoinverse_mul_self_of_fullColumnRank
    (A : Jacobian) (hA : Matrix.rank A = m) :
    A⁺ * A = 1 := by
  -- Evaluate the left-inverse identity on each standard basis vector, then read one coordinate.
  ext i j
  have hBasis :=
    congrArg (fun v : ConstraintPoint ↦ v i)
      (pseudoinverseMulVec_apply_toEuclideanLin_eq_self_of_fullColumnRank A hA
        (EuclideanSpace.single j (1 : ℝ)))
  change (A⁺ *ᵥ A.col j) i = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  simpa [Matrix.one_apply] using hBasis

/-- Helper for Chapter13 Lemma 13.6.4: matrix multiplication under `Matrix.toEuclideanLin`
matches composition of the two matrix actions. -/
private theorem toEuclideanLin_mul_apply
    {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  -- Evaluate the composed matrix action coordinatewise.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Helper for Chapter13 Lemma 13.6.4: `d̂_k` is the orthogonal projection of `d_k` onto the
range of `A_k`. -/
private lemma hatDirection_eq_rangeProjection
    (A : Jacobian) (d : Point) :
    powellYuanHatDirection (P̄[A]) d =
      A.toEuclideanLin.range.orthogonalProjectionOnto d := by
  -- Rewrite `d̂_k` as the `A A⁺` component and then identify that component with the range
  -- projection furnished by the real pseudoinverse.
  rw [powellYuanHatDirection_eq, powellYuanProjector_eq]
  calc
    d - Matrix.toEuclideanLin ((1 : HessianApproximation) - A * A⁺) d
        = d - (d - Matrix.toEuclideanLin (A * A⁺) d) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ = Matrix.toEuclideanLin (A * A⁺) d := by
          abel_nf
    _ = A.toEuclideanLin (Matrix.pseudoinverseMulVec A d) := by
          rw [toEuclideanLin_mul_apply]
          rfl
    _ = A.toEuclideanLin.range.orthogonalProjectionOnto d := by
          simpa using realToEuclideanLin_pseudoinverseMulVec A d

/-- Helper for Chapter13 Lemma 13.6.4: the projected tangential component `P̄_k d_k` is the
complement of the range projection of `d_k`. -/
private lemma projectedDirection_eq_sub_rangeProjection
    (A : Jacobian) (d : Point) :
    Matrix.toEuclideanLin (P̄[A]) d =
      d - A.toEuclideanLin.range.orthogonalProjectionOnto d := by
  -- Expand `P̄_k = I - A_k A_k⁺` and reuse the range-projection formula for `A_k A_k⁺ d_k`.
  rw [powellYuanProjector_eq]
  calc
    Matrix.toEuclideanLin ((1 : HessianApproximation) - A * A⁺) d
        = d - Matrix.toEuclideanLin (A * A⁺) d := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    _ = d - A.toEuclideanLin (Matrix.pseudoinverseMulVec A d) := by
          rw [toEuclideanLin_mul_apply]
          rfl
    _ = d - A.toEuclideanLin.range.orthogonalProjectionOnto d := by
          rw [realToEuclideanLin_pseudoinverseMulVec]

/-- Helper for Chapter13 Lemma 13.6.4: the normal and tangential Powell-Yuan components still
sum back to the original step. -/
private lemma hatDirection_add_projectedDirection
    (A : Jacobian) (d : Point) :
    powellYuanHatDirection (P̄[A]) d + Matrix.toEuclideanLin (P̄[A]) d = d := by
  -- Add the projection and its complement.
  rw [hatDirection_eq_rangeProjection, projectedDirection_eq_sub_rangeProjection]
  abel_nf

/-- Helper for Chapter13 Lemma 13.6.4: the Powell-Yuan hat direction lies in the range of the
stage Jacobian map. -/
private lemma hatDirection_mem_range
    (A : Jacobian) (d : Point) :
    powellYuanHatDirection (P̄[A]) d ∈ A.toEuclideanLin.range := by
  -- Rewrite `d̂_k` as the orthogonal range projection and read off the subtype witness.
  rw [hatDirection_eq_rangeProjection]
  exact (A.toEuclideanLin.range.orthogonalProjectionOnto d).2

/-- Helper for Chapter13 Lemma 13.6.4: applying the Powell-Yuan projector lands in the
orthogonal complement of the Jacobian range. -/
private lemma projector_apply_mem_rangeOrthogonal
    (A : Jacobian) (u : Point) :
    Matrix.toEuclideanLin (P̄[A]) u ∈ A.toEuclideanLin.rangeᗮ := by
  -- Identify `P̄[A] u` with the orthogonal-complement projection of `u`.
  rw [projectedDirection_eq_sub_rangeProjection]
  have hprojEq :
      ((A.toEuclideanLin.rangeᗮ).orthogonalProjectionOnto u : Point) =
        u - A.toEuclideanLin.range.orthogonalProjectionOnto u := by
    exact
      congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_orthogonal
          (K := A.toEuclideanLin.range)
          u)
  rw [← hprojEq]
  exact ((A.toEuclideanLin.rangeᗮ).orthogonalProjectionOnto u).2

/-- Helper for Chapter13 Lemma 13.6.4: the projected shifted gradient `P̄_k ḡ_k` also lies in
the orthogonal complement of the Jacobian range. -/
private lemma projectedBarGradient_mem_rangeOrthogonal
    (g : Point) (B : HessianApproximation) (A : Jacobian) (d : Point) :
    P̄ḡ[g, B, A, d] ∈ A.toEuclideanLin.rangeᗮ := by
  -- This is the projector-range statement specialized to the shifted gradient.
  rw [powellYuanProjectedBarGradient_eq]
  exact projector_apply_mem_rangeOrthogonal (A := A) (u := ḡ[g, B, A, d])

/-- Helper for Chapter13 Lemma 13.6.4: pairing any vector with its Powell-Yuan projected
tangential component gives the squared norm of that projected component. -/
private lemma input_inner_projectedDirection_eq_normSqCore
    (A : Jacobian) (u : Point) :
    inner ℝ u (Matrix.toEuclideanLin (P̄[A]) u) =
      ‖Matrix.toEuclideanLin (P̄[A]) u‖ ^ (2 : ℕ) := by
  let proj : Point :=
    ((A.toEuclideanLin.range.orthogonalProjectionOnto u : A.toEuclideanLin.range) : Point)
  let uPerp := Matrix.toEuclideanLin (P̄[A]) u
  have huPerp_eq :
      uPerp = u - proj := by
    -- Rewrite the projector image as the orthogonal-complement piece of `u`.
    dsimp [uPerp, proj]
    simpa using projectedDirection_eq_sub_rangeProjection (A := A) (d := u)
  have hdecomp : u = uPerp + proj := by
    -- Reassemble `u` from its range and orthogonal-complement components.
    exact sub_eq_iff_eq_add.mp huPerp_eq.symm
  have horth : inner ℝ proj uPerp = 0 := by
    -- The range projection is orthogonal to the tangential projector image.
    have horth' : inner ℝ uPerp proj = 0 := by
      exact (Submodule.mem_orthogonal' _ _).1
        (projector_apply_mem_rangeOrthogonal (A := A) (u := u))
        _ (A.toEuclideanLin.range.orthogonalProjectionOnto u).2
    simpa [real_inner_comm] using horth'
  -- Expand `u` along the orthogonal decomposition and keep only the self-pairing term.
  calc
    inner ℝ u uPerp = inner ℝ (uPerp + proj) uPerp := by rw [hdecomp]
    _ = inner ℝ uPerp uPerp + inner ℝ proj uPerp := by rw [inner_add_left]
    _ = inner ℝ uPerp uPerp := by rw [horth, add_zero]
    _ = ‖uPerp‖ ^ (2 : ℕ) := by rw [real_inner_self_eq_norm_sq]

/-- Helper for Chapter13 Lemma 13.6.4: pairing the shifted gradient `ḡ_k` with its projected
component `P̄_k ḡ_k` gives the squared norm of that projected component. -/
private lemma barGradient_inner_projectedBarGradient_eq_normSq
    (g : Point) (B : HessianApproximation) (A : Jacobian) (d : Point) :
    inner ℝ (ḡ[g, B, A, d]) (P̄ḡ[g, B, A, d]) =
      ‖P̄ḡ[g, B, A, d]‖ ^ (2 : ℕ) := by
  -- Specialize the general projector pairing identity to the shifted gradient input.
  simpa [powellYuanProjectedBarGradient_eq] using
    input_inner_projectedDirection_eq_normSqCore (A := A) (u := ḡ[g, B, A, d])

/-- Helper for Chapter13 Lemma 13.6.4: pairing any vector with its projector image onto
`range(A)ᗮ` gives the squared norm of that projector image. -/
private lemma input_inner_projectedDirection_eq_normSq
    (A : Jacobian) (u : Point) :
    inner ℝ u (Matrix.toEuclideanLin (P̄[A]) u) =
      ‖Matrix.toEuclideanLin (P̄[A]) u‖ ^ (2 : ℕ) := by
  -- Reuse the core projection identity directly.
  simpa using input_inner_projectedDirection_eq_normSqCore (A := A) (u := u)

/-- Helper for Chapter13 Lemma 13.6.4: the half-shifted projected pairing equals the expected
norm-square term plus an explicit skew correction coming from the nonsymmetric part of `B_k`. -/
private lemma halfShiftedProjectedBarGradientPairing_eq_normSq_add_skewCorrection
    (g : Point) (B : HessianApproximation) (A : Jacobian) (d : Point) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad) =
      ‖pgrad‖ ^ (2 : ℕ) +
        (1 / 2 : ℝ) *
          (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
            inner ℝ (Matrix.toEuclideanLin B dHat) pgrad) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  have hbar :
      inner ℝ (ḡ[g, B, A, d]) pgrad =
        inner ℝ g pgrad + inner ℝ (Matrix.toEuclideanLin B dHat) pgrad := by
    -- Unfold the shifted gradient once and separate its two contributions.
    rw [powellYuanBarGradient_eq]
    rw [inner_add_left]
  -- Separate the canonical `⟪ḡ_k, P̄_k ḡ_k⟫` term from the skew correction.
  calc
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad)
      =
        inner ℝ g pgrad +
          (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) pgrad +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad) := by
            rw [inner_add_left, inner_smul_left]
            norm_num
    _ = inner ℝ (ḡ[g, B, A, d]) pgrad +
          (1 / 2 : ℝ) *
            (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
              inner ℝ (Matrix.toEuclideanLin B dHat) pgrad) := by
            rw [hbar]
            ring
    _ = ‖pgrad‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) *
            (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
              inner ℝ (Matrix.toEuclideanLin B dHat) pgrad) := by
          rw [barGradient_inner_projectedBarGradient_eq_normSq (g := g) (B := B) (A := A) (d := d)]

/-- Helper for Chapter13 Lemma 13.6.4: vectors orthogonal to `range(A)` are annihilated by
`Aᵀ`. -/
private lemma orthogonalComplement_eq_zero_under_transpose
    (A : Jacobian) {v : Point}
    (hv : v ∈ A.toEuclideanLin.rangeᗮ) :
    Matrix.toEuclideanLin A.transpose v = 0 := by
  -- Convert geometric orthogonality into membership in the adjoint kernel.
  rw [LinearMap.orthogonal_range] at hv
  have hker : LinearMap.adjoint (Matrix.toEuclideanLin A) v = 0 := by
    simpa [LinearMap.mem_ker] using hv
  have hAdj : Matrix.toEuclideanLin A.transpose = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A))
  simpa [hAdj] using hker

/-- Helper for Chapter13 Lemma 13.6.4: the hat direction is orthogonal to the projected shifted
gradient. -/
private lemma hatDirection_inner_projectedBarGradient_eq_zero
    (g : Point) (B : HessianApproximation) (A : Jacobian) (d : Point) :
    inner ℝ (powellYuanHatDirection (P̄[A]) d) (P̄ḡ[g, B, A, d]) = 0 := by
  -- Pair the range component with the orthogonal-complement component.
  have hpgrad_orthogonal :
      ∀ v ∈ A.toEuclideanLin.range, inner ℝ (P̄ḡ[g, B, A, d]) v = 0 := by
    exact
      (Submodule.mem_orthogonal' _ _).1
        (projectedBarGradient_mem_rangeOrthogonal (g := g) (B := B) (A := A) (d := d))
  have horth :
      inner ℝ (P̄ḡ[g, B, A, d]) (powellYuanHatDirection (P̄[A]) d) = 0 := by
    exact
      hpgrad_orthogonal
        (powellYuanHatDirection (P̄[A]) d)
        (hatDirection_mem_range (A := A) (d := d))
  simpa [real_inner_comm] using horth

/-- Helper for Chapter13 Lemma 13.6.4: scaling a vector by `t / ‖v‖` produces a step of norm at
most `t`, with equality away from the zero branch. -/
private lemma scaledVector_norm_le
    (v : Point) {t : ℝ} (ht_nonneg : 0 ≤ t) :
    ‖((t / ‖v‖ : ℝ) • v : Point)‖ ≤ t := by
  -- Split on the zero vector so the division-by-zero branch collapses immediately.
  by_cases hv : v = 0
  · simp [hv, ht_nonneg]
  · have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hdiv : (t / ‖v‖) * ‖v‖ = t := by
      field_simp [hv_norm_pos.ne']
    calc
      ‖((t / ‖v‖ : ℝ) • v : Point)‖ = |t / ‖v‖| * ‖v‖ := norm_smul _ _
      _ = (t / ‖v‖) * ‖v‖ := by
            rw [abs_of_nonneg (div_nonneg ht_nonneg (norm_nonneg _))]
      _ ≤ t := by simp [hdiv]

/-- Helper for Chapter13 Lemma 13.6.4: the explicit projected Cauchy trial preserves the linear
constraint residual because both projected pieces are killed by `Aᵀ`. -/
private lemma projectedBarGradientTrialStep_residual_eq_constraintResidual
    (g : Point) (B : HessianApproximation) (A : Jacobian) (c : ConstraintPoint)
    (d : Point) (t : ℝ) :
    cdtConstraintResidual c A
      (powellYuanHatDirection (P̄[A]) d -
        ((t / ‖P̄ḡ[g, B, A, d]‖ : ℝ) • P̄ḡ[g, B, A, d])) =
      cdtConstraintResidual c A d := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  have hdBar_zero : Matrix.toEuclideanLin A.transpose dBar = 0 := by
    -- The tangential projected step lies in `range(A)ᗮ`.
    apply orthogonalComplement_eq_zero_under_transpose (A := A)
    simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
  have hpgrad_zero : Matrix.toEuclideanLin A.transpose pgrad = 0 := by
    -- The projected shifted gradient lies in the same orthogonal complement.
    apply orthogonalComplement_eq_zero_under_transpose (A := A)
    simpa [pgrad] using
      projectedBarGradient_mem_rangeOrthogonal (g := g) (B := B) (A := A) (d := d)
  have hHat_image :
      Matrix.toEuclideanLin A.transpose dHat =
        Matrix.toEuclideanLin A.transpose d := by
    -- Insert the vanishing tangential part into the Jacobian transpose image.
    calc
      Matrix.toEuclideanLin A.transpose dHat
          = Matrix.toEuclideanLin A.transpose dHat +
              Matrix.toEuclideanLin A.transpose dBar := by
                rw [hdBar_zero, add_zero]
      _ = Matrix.toEuclideanLin A.transpose (dHat + dBar) := by
            rw [LinearMap.map_add]
      _ = Matrix.toEuclideanLin A.transpose d := by
            rw [hatDirection_add_projectedDirection]
  -- Expand the affine residual and eliminate both projected pieces under `Aᵀ`.
  calc
    cdtConstraintResidual c A
        (powellYuanHatDirection (P̄[A]) d -
          ((t / ‖P̄ḡ[g, B, A, d]‖ : ℝ) • P̄ḡ[g, B, A, d]))
        = c + Matrix.toEuclideanLin A.transpose dHat := by
            simp [cdtConstraintResidual, dHat, pgrad, LinearMap.map_sub,
              hpgrad_zero]
    _ = c + Matrix.toEuclideanLin A.transpose d := by rw [hHat_image]
    _ = cdtConstraintResidual c A d := by rfl

/-- Helper for Chapter13 Lemma 13.6.4: the explicit projected Cauchy trial remains feasible for
the Step-2 subproblem whenever its scalar parameter stays within the reduced radius. -/
private lemma projectedCauchyTrial_mem_cdtFeasibleSet
    (g : Point) (B : HessianApproximation) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d)
    {t : ℝ} (ht_nonneg : 0 ≤ t) (ht_le : t ≤ Δ̄[Δ, A, d]) :
    powellYuanHatDirection (P̄[A]) d -
        ((t / ‖P̄ḡ[g, B, A, d]‖ : ℝ) • P̄ḡ[g, B, A, d]) ∈
      cdtFeasibleSet Δ ξ c A := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let trial := dHat - ((t / ‖pgrad‖ : ℝ) • pgrad)
  have hsol_data :
      d ∈ cdtFeasibleSet Δ ξ c A ∧ IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) d :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ d).1 hsol
  have hfeas : ‖d‖ ≤ Δ ∧ ‖cdtConstraintResidual c A d‖ ≤ ξ :=
    (mem_cdtFeasibleSet_iff Δ ξ c A d).1 hsol_data.1
  have hDelta_nonneg : 0 ≤ Δ := le_trans (norm_nonneg _) hfeas.1
  have hHat_norm_le : ‖dHat‖ ≤ Δ := by
    -- Orthogonal projection onto the range does not increase the norm.
    calc
      ‖dHat‖ = ‖A.toEuclideanLin.range.orthogonalProjectionOnto d‖ := by
        dsimp [dHat]
        rw [hatDirection_eq_rangeProjection]
        change
          ‖↑(A.toEuclideanLin.range.orthogonalProjectionOnto d)‖ =
            ‖↑(A.toEuclideanLin.range.orthogonalProjectionOnto d)‖
        rfl
      _ ≤ ‖d‖ := by
            simpa using
              (Submodule.norm_orthogonalProjectionOnto_apply_le (K := A.toEuclideanLin.range) d)
      _ ≤ Δ := hfeas.1
  have hscale_norm_le :
      ‖((t / ‖pgrad‖ : ℝ) • pgrad : Point)‖ ≤ t :=
    scaledVector_norm_le (v := pgrad) ht_nonneg
  have htrial_sq :
      ‖trial‖ ^ (2 : ℕ) ≤ ‖dHat‖ ^ (2 : ℕ) + t ^ (2 : ℕ) := by
    -- Orthogonality splits the squared norm of the trial step.
    have horth0 : inner ℝ dHat pgrad = 0 := by
      simpa [dHat, pgrad] using
        hatDirection_inner_projectedBarGradient_eq_zero (g := g) (B := B) (A := A) (d := d)
    have horth :
        inner ℝ dHat (((t / ‖pgrad‖ : ℝ) • pgrad : Point)) = 0 := by
      simp [inner_smul_right, horth0]
    have hsplit :
        ‖trial‖ ^ (2 : ℕ) =
          ‖dHat‖ ^ (2 : ℕ) + ‖((t / ‖pgrad‖ : ℝ) • pgrad : Point)‖ ^ (2 : ℕ) := by
      simpa [trial, dHat, pgrad, pow_two] using
        (norm_sub_sq_eq_norm_sq_add_norm_sq_real
          (x := dHat)
          (y := ((t / ‖pgrad‖ : ℝ) • pgrad : Point))
          horth)
    nlinarith [hsplit, hscale_norm_le, norm_nonneg (((t / ‖pgrad‖ : ℝ) • pgrad : Point)),
      norm_nonneg dHat, ht_nonneg]
  have hbase_nonneg : 0 ≤ Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    nlinarith [hHat_norm_le, hDelta_nonneg, norm_nonneg dHat]
  have ht_sq :
      t ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    -- The reduced-radius bound is exactly the remaining squared trust-region budget.
    rw [powellYuanReducedTrustRegionRadius_eq] at ht_le
    nlinarith [ht_nonneg, ht_le, Real.sq_sqrt hbase_nonneg]
  have htrial_norm : ‖trial‖ ≤ Δ := by
    -- Compare squared norms and use the nonnegativity of the trust-region radius.
    have htrial_sq_le : ‖trial‖ ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) := by
      nlinarith [htrial_sq, ht_sq]
    exact (sq_le_sq₀ (norm_nonneg _) hDelta_nonneg).mp htrial_sq_le
  have htrial_residual :
      ‖cdtConstraintResidual c A trial‖ ≤ ξ := by
    -- The projected Cauchy trial leaves the linearized residual unchanged.
    have htrial_residual_eq :
        cdtConstraintResidual c A trial = cdtConstraintResidual c A d := by
      simpa [trial, dHat, pgrad] using
        projectedBarGradientTrialStep_residual_eq_constraintResidual
          (g := g)
          (B := B)
          (A := A)
          (c := c)
          (d := d)
          (t := t)
    rw [htrial_residual_eq]
    exact hfeas.2
  -- Package the trust-region and residual bounds back into feasible-set membership.
  rw [mem_cdtFeasibleSet_iff]
  simpa [trial, dHat, pgrad] using And.intro htrial_norm htrial_residual

/-- Helper for Chapter13 Lemma 13.6.4: the tangential projected step `P̄_k d_k` fits inside the
reduced trust-region radius `Δ̄_k`. -/
private lemma projectedDirection_norm_le_reducedRadius
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    ‖Matrix.toEuclideanLin (P̄[A]) d‖ ≤ Δ̄[Δ, A, d] := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  have hsol_data :
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) d :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ d).1 hsol
  have hfeas : ‖d‖ ≤ Δ ∧ ‖cdtConstraintResidual c A d‖ ≤ ξ :=
    (mem_cdtFeasibleSet_iff Δ ξ c A d).1 hsol_data.1
  have hDelta_nonneg : 0 ≤ Δ := le_trans (norm_nonneg _) hfeas.1
  have horth : inner ℝ dHat dBar = 0 := by
    -- The normal component lies in `range(A)`, while the tangential component lies in `range(A)ᗮ`.
    have hdBar_orthogonal :
        ∀ v ∈ A.toEuclideanLin.range, inner ℝ dBar v = 0 := by
      exact
        (Submodule.mem_orthogonal' _ _).1
          (projector_apply_mem_rangeOrthogonal (A := A) (u := d))
    have horth' : inner ℝ dBar dHat = 0 := by
      exact
        hdBar_orthogonal
          dHat
          (hatDirection_mem_range (A := A) (d := d))
    simpa [dHat, dBar, real_inner_comm] using horth'
  have hstep_sq :
      ‖d‖ ^ (2 : ℕ) = ‖dHat‖ ^ (2 : ℕ) + ‖dBar‖ ^ (2 : ℕ) := by
    -- Split the Step-2 direction into its orthogonal range and tangential pieces.
    calc
      ‖d‖ ^ (2 : ℕ) = ‖dHat + dBar‖ ^ (2 : ℕ) := by
            rw [hatDirection_add_projectedDirection]
      _ = ‖dHat‖ ^ (2 : ℕ) + ‖dBar‖ ^ (2 : ℕ) := by
            simpa [pow_two] using
              (norm_add_sq_eq_norm_sq_add_norm_sq_real (x := dHat) (y := dBar) horth)
  have hdBar_sq :
      ‖dBar‖ ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    -- Feasibility of `d_k` leaves exactly the reduced-radius budget for `P̄_k d_k`.
    nlinarith [hstep_sq, hfeas.1, norm_nonneg d, hDelta_nonneg, norm_nonneg dHat]
  have hbase_nonneg : 0 ≤ Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    nlinarith [hfeas.1, norm_nonneg d, hDelta_nonneg, norm_nonneg dHat]
  rw [powellYuanReducedTrustRegionRadius_eq]
  -- Convert the squared-norm estimate to the source reduced-radius formula.
  have hsqrt_sq :
      (Real.sqrt (Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ))) ^ (2 : ℕ) =
        Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    simpa [pow_two] using Real.sq_sqrt hbase_nonneg
  have hsq_le :
      ‖dBar‖ ^ (2 : ℕ) ≤ (Real.sqrt (Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ))) ^ (2 : ℕ) := by
    simpa [hsqrt_sq] using hdBar_sq
  exact
    (sq_le_sq₀ (norm_nonneg dBar)
      (Real.sqrt_nonneg (Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ)))).mp hsq_le

/-- Helper for Chapter13 Lemma 13.6.4: every tangential step in the reduced ball lifts to a
Step-2 feasible competitor of the form `d̂_k + s`. -/
private lemma projectedCompetitor_mem_cdtFeasibleSet_of_mem_reducedBall
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d s : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d)
    (hs_orth : s ∈ A.toEuclideanLin.rangeᗮ)
    (hs_norm : ‖s‖ ≤ Δ̄[Δ, A, d]) :
    powellYuanHatDirection (P̄[A]) d + s ∈ cdtFeasibleSet Δ ξ c A := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let trial := dHat + s
  have hsol_data :
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) d :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ d).1 hsol
  have hfeas : ‖d‖ ≤ Δ ∧ ‖cdtConstraintResidual c A d‖ ≤ ξ :=
    (mem_cdtFeasibleSet_iff Δ ξ c A d).1 hsol_data.1
  have hDelta_nonneg : 0 ≤ Δ := le_trans (norm_nonneg _) hfeas.1
  have hHat_norm_le : ‖dHat‖ ≤ Δ := by
    -- Orthogonal projection onto `range(A)` does not increase the norm.
    calc
      ‖dHat‖ = ‖A.toEuclideanLin.range.orthogonalProjectionOnto d‖ := by
        dsimp [dHat]
        rw [hatDirection_eq_rangeProjection]
        change
          ‖↑(A.toEuclideanLin.range.orthogonalProjectionOnto d)‖ =
            ‖↑(A.toEuclideanLin.range.orthogonalProjectionOnto d)‖
        rfl
      _ ≤ ‖d‖ := by
            simpa using
              (Submodule.norm_orthogonalProjectionOnto_apply_le (K := A.toEuclideanLin.range) d)
      _ ≤ Δ := hfeas.1
  have hs_zero : Matrix.toEuclideanLin A.transpose s = 0 := by
    -- Tangential competitors are annihilated by the transpose Jacobian.
    exact orthogonalComplement_eq_zero_under_transpose (A := A) hs_orth
  have hHat_image :
      Matrix.toEuclideanLin A.transpose dHat =
        Matrix.toEuclideanLin A.transpose d := by
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    have hdBar_zero : Matrix.toEuclideanLin A.transpose dBar = 0 := by
      -- The original tangential component is also killed by `Aᵀ`.
      apply orthogonalComplement_eq_zero_under_transpose (A := A)
      simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
    -- Insert the vanishing tangential image to recover `Aᵀ d`.
    calc
      Matrix.toEuclideanLin A.transpose dHat
          = Matrix.toEuclideanLin A.transpose dHat +
              Matrix.toEuclideanLin A.transpose dBar := by
                rw [hdBar_zero, add_zero]
      _ = Matrix.toEuclideanLin A.transpose (dHat + dBar) := by
            rw [LinearMap.map_add]
      _ = Matrix.toEuclideanLin A.transpose d := by
            rw [hatDirection_add_projectedDirection]
  have horth : inner ℝ dHat s = 0 := by
    -- The lifted competitor keeps the normal and tangential pieces orthogonal.
    have hs_orthogonal :
        ∀ v ∈ A.toEuclideanLin.range, inner ℝ s v = 0 := by
      exact (Submodule.mem_orthogonal' _ _).1 hs_orth
    have horth' : inner ℝ s dHat = 0 := by
      exact hs_orthogonal dHat (hatDirection_mem_range (A := A) (d := d))
    have hcomm : inner ℝ dHat s = inner ℝ s dHat := by
      simpa using real_inner_comm s dHat
    rw [hcomm]
    exact horth'
  have htrial_sq :
      ‖trial‖ ^ (2 : ℕ) = ‖dHat‖ ^ (2 : ℕ) + ‖s‖ ^ (2 : ℕ) := by
    -- Orthogonality splits the squared norm of `d̂_k + s`.
    simpa [trial, pow_two] using
      (norm_add_sq_eq_norm_sq_add_norm_sq_real (x := dHat) (y := s) horth)
  have hbase_nonneg : 0 ≤ Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    nlinarith [hHat_norm_le, hDelta_nonneg, norm_nonneg dHat]
  have hs_sq :
      ‖s‖ ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    -- The reduced-radius cap is exactly the leftover trust-region budget.
    rw [powellYuanReducedTrustRegionRadius_eq] at hs_norm
    nlinarith [hs_norm, Real.sq_sqrt hbase_nonneg, norm_nonneg s]
  have htrial_norm : ‖trial‖ ≤ Δ := by
    -- Reassemble the lifted competitor and compare its squared norm with `Δ²`.
    have htrial_sq_le : ‖trial‖ ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) := by
      nlinarith [htrial_sq, hs_sq]
    exact (sq_le_sq₀ (norm_nonneg _) hDelta_nonneg).mp htrial_sq_le
  have htrial_residual :
      ‖cdtConstraintResidual c A trial‖ ≤ ξ := by
    -- Tangential competitors preserve the linearized residual.
    have htrial_residual_eq :
        cdtConstraintResidual c A trial = cdtConstraintResidual c A d := by
      calc
        cdtConstraintResidual c A trial = c + Matrix.toEuclideanLin A.transpose dHat := by
            simp [cdtConstraintResidual, trial, LinearMap.map_add, hs_zero]
        _ = c + Matrix.toEuclideanLin A.transpose d := by rw [hHat_image]
        _ = cdtConstraintResidual c A d := by rfl
    simpa [htrial_residual_eq] using hfeas.2
  -- Package the lifted competitor back into the Step-2 feasible set.
  rw [mem_cdtFeasibleSet_iff]
  simpa [trial, dHat] using And.intro htrial_norm htrial_residual


/-- Helper for Chapter13 Lemma 13.6.4: a Step-2 solution dominates every feasible competitor in
the CDT objective. -/
private lemma cdtObjective_le_of_isCdtSolution
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d s : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d)
    (hs : s ∈ cdtFeasibleSet Δ ξ c A) :
    cdtObjective B g d ≤ cdtObjective B g s := by
  -- Unpack the minimizer field from `IsCdtSolution` and apply it to the competitor `s`.
  have hsol_data :
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) d :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ d).1 hsol
  exact hsol_data.2 hs

/-- Helper for Chapter13 Lemma 13.6.4: translating the CDT objective from the normal component
`d̂_k` to `d̂_k + s` isolates the half-shifted linear term together with the mixed Hessian term
that remains without a symmetry hypothesis on `B_k`. -/
private lemma cdtObjective_hatDirection_add_eq_halfShiftedModelEarly
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d s : Point) :
    cdtObjective B g (powellYuanHatDirection (P̄[A]) d + s) =
      cdtObjective B g (powellYuanHatDirection (P̄[A]) d) +
        inner ℝ
          (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))
          s +
        (1 / 2 : ℝ) *
          inner ℝ (powellYuanHatDirection (P̄[A]) d) (Matrix.toEuclideanLin B s) +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  have h :
      cdtObjective B g (dHat + s) =
        cdtObjective B g dHat +
          inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) s +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
          (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) := by
    -- Expand the quadratic model at `d̂_k` and collect the half-shifted linear term explicitly.
    unfold cdtObjective
    simp only [one_div, inner_add_left, inner_add_right, inner_smul_left, LinearMap.map_add]
    rw [real_inner_comm s (Matrix.toEuclideanLin B dHat)]
    simp
    ring
  simpa [dHat] using h

/-- Helper for Chapter13 Lemma 13.6.4: specializing the translated objective formula to the
actual step `d_k = d̂_k + P̄_k d_k` rewrites the Step-2 objective at `d_k` in the normalized
Powell-Yuan coordinates used in the source proof. -/
private lemma cdtObjective_eq_hatDirectionObjective_add_halfShiftedModelEarly
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d : Point) :
    cdtObjective B g d =
      cdtObjective B g (powellYuanHatDirection (P̄[A]) d) +
        inner ℝ
          (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))
          (Matrix.toEuclideanLin (P̄[A]) d) +
        (1 / 2 : ℝ) *
          inner ℝ (powellYuanHatDirection (P̄[A]) d)
            (Matrix.toEuclideanLin B (Matrix.toEuclideanLin (P̄[A]) d)) +
        (1 / 2 : ℝ) *
          inner ℝ (Matrix.toEuclideanLin (P̄[A]) d)
            (Matrix.toEuclideanLin B (Matrix.toEuclideanLin (P̄[A]) d)) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  have hdecomp : dHat + dBar = d := by
    -- Reuse the normal-plus-tangential decomposition before specializing the model formula.
    simpa [dHat, dBar] using hatDirection_add_projectedDirection (A := A) (d := d)
  -- Replace `d_k` by `d̂_k + P̄_k d_k` before invoking the translated objective identity.
  calc
    cdtObjective B g d = cdtObjective B g (dHat + dBar) := by
      rw [hdecomp]
    _ =
        cdtObjective B g dHat +
          inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
      simpa [dHat, dBar] using
        (cdtObjective_hatDirection_add_eq_halfShiftedModelEarly
          (B := B)
          (g := g)
          (A := A)
          (d := d)
          (s := dBar))

/-- Helper for Chapter13 Lemma 13.6.4: the exact half-shifted owner is the ordinary quadratic
model for the symmetrized Hessian `((1 / 2) • (B + Bᵀ))`. -/
private lemma halfShiftedModel_eq_symmetrizedQuadraticEarly
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d s : Point) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let Bsym : HessianApproximation := (1 / 2 : ℝ) • (B + B.transpose)
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) s +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) =
      inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) s +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let Bsym : HessianApproximation := (1 / 2 : ℝ) • (B + B.transpose)
  have htranspose_apply :
      Matrix.toEuclideanLin B.transpose = LinearMap.adjoint (Matrix.toEuclideanLin B) := by
    -- Rewrite the transpose action as the adjoint of the original matrix action.
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := B))
  have htranspose_pair :
      inner ℝ (Matrix.toEuclideanLin B.transpose dHat) s =
        inner ℝ dHat (Matrix.toEuclideanLin B s) := by
    -- The transpose term is exactly the adjoint pairing.
    rw [htranspose_apply]
    exact LinearMap.adjoint_inner_left (Matrix.toEuclideanLin B) s dHat
  have htranspose_quadratic :
      inner ℝ s (Matrix.toEuclideanLin B.transpose s) =
        inner ℝ s (Matrix.toEuclideanLin B s) := by
    -- On a single vector, the transpose contributes the same quadratic form.
    rw [htranspose_apply]
    simpa [real_inner_comm] using
      (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin B) s s)
  have hsymPair :
      inner ℝ (Matrix.toEuclideanLin Bsym dHat) s =
        (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) s +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) := by
    -- Expand the symmetrized Hessian on the mixed pairing once.
    dsimp [Bsym]
    calc
      inner ℝ (Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) dHat) s
          =
        inner ℝ
          ((1 / 2 : ℝ) •
            (Matrix.toEuclideanLin B dHat + Matrix.toEuclideanLin B.transpose dHat))
          s := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) s +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) := by
            rw [inner_smul_left, inner_add_left, htranspose_pair]
            norm_num
            ring
  have hsymQuadratic :
      inner ℝ s (Matrix.toEuclideanLin Bsym s) = inner ℝ s (Matrix.toEuclideanLin B s) := by
    -- The quadratic form is unchanged by symmetrization.
    dsimp [Bsym]
    calc
      inner ℝ s (Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) s)
          =
        inner ℝ s
          ((1 / 2 : ℝ) •
            (Matrix.toEuclideanLin B s + Matrix.toEuclideanLin B.transpose s)) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = inner ℝ s (Matrix.toEuclideanLin B s) := by
            rw [inner_smul_right, inner_add_right, htranspose_quadratic]
            norm_num
            ring
  -- Expand the symmetrized Hessian once and collect the matching half-shifted terms.
  calc
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) s +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s)
      = inner ℝ g s +
          (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) s +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
          (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) := by
            rw [inner_add_left, inner_smul_left]
            norm_num
    _ = inner ℝ g s +
          inner ℝ (Matrix.toEuclideanLin Bsym dHat) s +
          (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) := by
            rw [hsymPair, hsymQuadratic]
            ring
    _ = inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) s +
          (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) := by
            rw [inner_add_left]

/-- Helper for Chapter13 Lemma 13.6.4: the Step-2 minimizer `d_k` induces a minimizer of the
reduced symmetrized quadratic model on the tangential reduced ball. -/
private lemma projectedReducedSymmetricComparison
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d s : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d)
    (hs_orth : s ∈ A.toEuclideanLin.rangeᗮ)
    (hs_norm : ‖s‖ ≤ Δ̄[Δ, A, d]) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
      inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) s +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let trial := dHat + s
  have htrialFeasible :
      trial ∈ cdtFeasibleSet Δ ξ c A := by
    -- Lift the reduced tangential competitor back to the original Step-2 feasible set.
    simpa [trial, dHat] using
      projectedCompetitor_mem_cdtFeasibleSet_of_mem_reducedBall
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        (s := s)
        hsol
        hs_orth
        hs_norm
  have hcompare :
      cdtObjective B g d ≤ cdtObjective B g trial :=
    cdtObjective_le_of_isCdtSolution
      (B := B)
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      (s := trial)
      hsol
      htrialFeasible
  have hleft :
      cdtObjective B g d =
        cdtObjective B g dHat +
          (inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
    -- Rewrite the actual Step-2 objective in the reduced symmetrized coordinates.
    have hrewrite :=
      cdtObjective_eq_hatDirectionObjective_add_halfShiftedModelEarly
        (B := B)
        (g := g)
        (A := A)
        (d := d)
    have hmodel :
        inner ℝ
            (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) =
          inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) := by
      simpa [dHat, dBar, Bsym] using
        (halfShiftedModel_eq_symmetrizedQuadraticEarly
          (B := B) (g := g) (A := A) (d := d) (s := dBar))
    calc
      cdtObjective B g d
          =
        cdtObjective B g dHat +
          (inner ℝ
              (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)) := by
              simpa [dHat, dBar, add_assoc] using hrewrite
      _ =
        cdtObjective B g dHat +
          (inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
              rw [hmodel]
  have hright :
      cdtObjective B g trial =
        cdtObjective B g dHat +
          (inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) s +
            (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s)) := by
    -- The lifted reduced competitor is governed by the same symmetrized quadratic model.
    have hrewrite :=
      cdtObjective_hatDirection_add_eq_halfShiftedModelEarly
        (B := B)
        (g := g)
        (A := A)
        (d := d)
        (s := s)
    have hmodel :
        inner ℝ
            (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) s +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
            (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) =
          inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) s +
            (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) := by
      simpa [dHat, Bsym] using
        (halfShiftedModel_eq_symmetrizedQuadraticEarly
          (B := B) (g := g) (A := A) (d := d) (s := s))
    calc
      cdtObjective B g trial
          =
        cdtObjective B g dHat +
          (inner ℝ
              (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) s +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
            (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s)) := by
              simpa [trial, dHat, add_assoc] using hrewrite
      _ =
        cdtObjective B g dHat +
          (inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) s +
            (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s)) := by
              rw [hmodel]
  -- Cancel the common `cdtObjective B g dHat` term after both sides are in reduced coordinates.
  linarith [hcompare, hleft, hright]

/-- Helper for Chapter13 Lemma 13.6.4: along the reduced symmetrized quadratic model, the value
cannot decrease further when moving from `d̄_k` back toward `0`, so the endpoint derivative is
nonnegative in the direction `-d̄_k`. -/
private lemma projectedReducedModel_monotoneToZero
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
        inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤ 0 := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let L :=
    inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar
  let Q := inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)
  have hdBar_orth :
      dBar ∈ A.toEuclideanLin.rangeᗮ := by
    -- The projected tangential step lies in the orthogonal complement of `range(A)`.
    simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
  have hdBar_norm :
      ‖dBar‖ ≤ Δ̄[Δ, A, d] := by
    -- Feasibility of `d_k` bounds the reduced tangential component by the reduced radius.
    simpa [dBar] using
      projectedDirection_norm_le_reducedRadius
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hcompare :
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        0 ≤ -t * (L + Q) + (1 / 2 : ℝ) * t ^ (2 : ℕ) * Q := by
    intro t ht_nonneg ht_le_one
    let α : ℝ := 1 - t
    have hα_nonneg : 0 ≤ α := sub_nonneg.mpr ht_le_one
    have hα_le_one : α ≤ 1 := by
      dsimp [α]
      linarith
    have hs_orth : α • dBar ∈ A.toEuclideanLin.rangeᗮ := by
      -- The reduced segment stays inside the tangential subspace.
      exact Submodule.smul_mem _ α hdBar_orth
    have hs_norm : ‖α • dBar‖ ≤ Δ̄[Δ, A, d] := by
      -- Segment contraction keeps the scaled tangential step in the reduced ball.
      rw [norm_smul, Real.norm_of_nonneg hα_nonneg]
      nlinarith [hdBar_norm, hα_nonneg, hα_le_one, norm_nonneg dBar]
    have hmodel :=
      projectedReducedSymmetricComparison
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        (s := α • dBar)
        hsol
        hs_orth
        hs_norm
    have hscaled :
        inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) (α • dBar) +
            (1 / 2 : ℝ) * inner ℝ (α • dBar) (Matrix.toEuclideanLin Bsym (α • dBar)) =
          α * L + (1 / 2 : ℝ) * α ^ (2 : ℕ) * Q := by
      -- Expand the reduced model on the segment `α • d̄_k`.
      dsimp [L, Q]
      rw [inner_smul_right, LinearMap.map_smul, inner_smul_left, inner_smul_right]
      simp [pow_two]
      ring
    have hmodel' :
        inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
          inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) (α • dBar) +
            (1 / 2 : ℝ) * inner ℝ (α • dBar) (Matrix.toEuclideanLin Bsym (α • dBar)) := by
      simpa [dHat, dBar, Bsym] using hmodel
    have hsegment :
        inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
          α * L + (1 / 2 : ℝ) * α ^ (2 : ℕ) * Q := by
      rw [hscaled] at hmodel'
      simpa [L, Q] using hmodel'
    -- Rewrite the segment comparison in the derivative-at-the-endpoint normal form.
    have hrewrite :
        α * L + (1 / 2 : ℝ) * α ^ (2 : ℕ) * Q -
            (inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
              (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) =
          -t * (L + Q) + (1 / 2 : ℝ) * t ^ (2 : ℕ) * Q := by
      dsimp [α, L, Q]
      ring
    have hnonneg :
        0 ≤ α * L + (1 / 2 : ℝ) * α ^ (2 : ℕ) * Q -
          (inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
      linarith [hsegment]
    rw [hrewrite] at hnonneg
    exact hnonneg
  by_contra hmono
  have hmono_pos : 0 < L + Q := by
    dsimp [L, Q] at hmono
    linarith
  let t : ℝ := min 1 ((L + Q) / (|Q| + 1))
  have ht_pos : 0 < t := by
    -- Choose a positive segment scale small enough for the linear term to dominate.
    have hdiv_pos : 0 < (L + Q) / (|Q| + 1) := by
      have hden_pos : 0 < |Q| + 1 := by positivity
      exact div_pos hmono_pos hden_pos
    exact lt_min one_pos hdiv_pos
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    exact min_le_left _ _
  have hsmall :
      t * (|Q| + 1) ≤ L + Q := by
    have ht_le :
        t ≤ (L + Q) / (|Q| + 1) := by
      dsimp [t]
      exact min_le_right _ _
    have habs_nonneg : 0 ≤ |Q| + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right ht_le habs_nonneg
    have hden_ne : |Q| + 1 ≠ 0 := by positivity
    calc
      t * (|Q| + 1) ≤ ((L + Q) / (|Q| + 1)) * (|Q| + 1) := hmul
      _ = L + Q := by field_simp [hden_ne]
  have hQhalf :
      (1 / 2 : ℝ) * t * Q ≤ (1 / 2 : ℝ) * (L + Q) := by
    -- The quadratic contribution stays below half of the positive endpoint slope.
    have hQabs :
        (1 / 2 : ℝ) * t * Q ≤ (1 / 2 : ℝ) * t * |Q| := by
      have hQle : Q ≤ |Q| := le_abs_self Q
      nlinarith [hQle, ht_nonneg]
    have hQsmall :
        (1 / 2 : ℝ) * t * |Q| ≤ (1 / 2 : ℝ) * (L + Q) := by
      nlinarith [hsmall, ht_nonneg]
    exact le_trans hQabs hQsmall
  have hstrict :
      -t * (L + Q) + (1 / 2 : ℝ) * t ^ (2 : ℕ) * Q < 0 := by
    -- The chosen segment scale makes the first-order decrease dominate the quadratic remainder.
    have hinner :
        -(L + Q) + (1 / 2 : ℝ) * t * Q < 0 := by
      nlinarith [hmono_pos, hQhalf]
    have hfactor :
        -t * (L + Q) + (1 / 2 : ℝ) * t ^ (2 : ℕ) * Q =
          t * (-(L + Q) + (1 / 2 : ℝ) * t * Q) := by
      ring
    rw [hfactor]
    exact mul_neg_of_pos_of_neg ht_pos hinner
  have hnonneg := hcompare ht_nonneg ht_le_one
  linarith

/-- Helper for Chapter13 Lemma 13.6.4: if the trial residual norm is no larger than `‖c‖`,
then the midpoint residual from `(13.6.30)` is also bounded by `‖c‖`. -/
private lemma midpointConstraintResidualNorm_le
    (c : ConstraintPoint) (A : Jacobian) (d : Point)
    (hres : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖) :
    ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤ ‖c‖ := by
  -- Rewrite the midpoint residual as the average of the current and trial residuals.
  have hmid :
      (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • cdtConstraintResidual c A d =
        c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d := by
    calc
      (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • cdtConstraintResidual c A d
          = (1 / 2 : ℝ) • c +
              (1 / 2 : ℝ) • (c + Matrix.toEuclideanLin A.transpose d) := by
                rfl
      _ = (1 / 2 : ℝ) • c +
            ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) := by
              rw [smul_add]
      _ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • c +
            (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d := by
              rw [← add_assoc, ← add_smul]
      _ = c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d := by
            norm_num
  rw [← hmid]
  -- The triangle inequality reduces the claim to the assumed trial-residual bound.
  calc
    ‖(1 / 2 : ℝ) • c + (1 / 2 : ℝ) • cdtConstraintResidual c A d‖
        ≤ ‖(1 / 2 : ℝ) • c‖ + ‖(1 / 2 : ℝ) • cdtConstraintResidual c A d‖ :=
          norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖c‖ + (1 / 2 : ℝ) * ‖cdtConstraintResidual c A d‖ := by
          rw [norm_smul, norm_smul]
          norm_num
    _ ≤ ‖c‖ := by
          nlinarith [hres, norm_nonneg c]

/-- Helper for Chapter13 Lemma 13.6.4: the transpose pseudoinverse action is bounded by the
operator norm `‖A⁺‖`. -/
private lemma pseudoinverseTranspose_apply_norm_le
    (A : Jacobian) (c : ConstraintPoint) :
    ‖(A⁺).transpose.toEuclideanLin c‖ ≤ ‖A⁺‖ * ‖c‖ := by
  -- Apply the `L2` operator-norm estimate to `(A⁺)ᵀ` and rewrite the matrix norm once.
  calc
    ‖(A⁺).transpose.toEuclideanLin c‖ ≤ ‖(A⁺).transpose‖ * ‖c‖ := by
      simpa [Matrix.toLpLin_apply] using
        (Matrix.l2_opNorm_mulVec (A := (A⁺).transpose) c)
    _ = ‖A⁺‖ * ‖c‖ := by
      congr 1
      simpa using (Matrix.l2_opNorm_conjTranspose (A := A⁺))

/-- Helper for Chapter13 Lemma 13.6.4: the scaled pseudoinverse correction reduces to the scalar
multiple `(1 - α) • c` once `A⁺ * A = 1` is available. -/
private lemma scaledPseudoinverseCorrection_eq_smul
    (c : ConstraintPoint) (A : Jacobian) (α : ℝ)
    (hleftInv : A⁺ * A = 1) :
    c - A.transpose.toEuclideanLin (α • (A⁺).transpose.toEuclideanLin c) =
      (1 - α) • c := by
  -- Normalize the transpose composite at the matrix-action level before using `A⁺ * A = 1`.
  calc
    c - A.transpose.toEuclideanLin (α • (A⁺).transpose.toEuclideanLin c)
        = c - α • (A.transpose.toEuclideanLin ((A⁺).transpose.toEuclideanLin c)) := by
            rw [LinearMap.map_smul]
    _ = c - α • ((A.transpose * (A⁺).transpose).toEuclideanLin c) := by
          rw [← toEuclideanLin_mul_apply]
    _ = c - α • (((A⁺ * A).transpose).toEuclideanLin c) := by
          rw [← Matrix.transpose_mul]
    _ = c - α • c := by
          rw [hleftInv]
          simp
    _ = (1 - α) • c := by
          simp [sub_smul]

/-- Helper for Chapter13 Lemma 13.6.4: the residual-decrease lower bound from Lemma 13.6.3
depends only on the Section 13.3 branch estimate, full column rank, and the Step-2 residual
bound. -/
private theorem powellYuanConstraintResidualDecreaseLowerBound
    (c : ConstraintPoint)
    (A : Jacobian)
    (d : Point)
    (trustRegionRadius ξ b2 : ℝ)
    (h_b2 : 0 ≤ b2)
    (h_trustRegionRadius : 0 ≤ trustRegionRadius)
    (hA_fullColumnRank : Matrix.rank A = m)
    (hSection13325 : powellYuanSection13325 c A trustRegionRadius ξ b2)
    (hConstraintCondition :
      ‖cdtConstraintResidual c A d‖ ≤ ξ) :
    ‖c‖ - ‖cdtConstraintResidual c A d‖ ≥
      min ‖c‖ ((b2 * trustRegionRadius) / ‖A⁺‖) := by
  rw [ge_iff_le]
  rw [powellYuanSection13325_iff] at hSection13325
  rcases hSection13325 with ⟨hLargeRadius, hSmallRadius⟩
  by_cases hcase : b2 * trustRegionRadius ≥ ‖(A⁺).transpose.toEuclideanLin c‖
  · have hξ_zero : ξ = 0 := hLargeRadius hcase
    have hResidual_zero : ‖cdtConstraintResidual c A d‖ = 0 := by
      -- The residual norm is squeezed between `0` and the vanishing threshold `ξ`.
      refine le_antisymm ?_ (norm_nonneg _)
      simpa [hξ_zero] using hConstraintCondition
    calc
      min ‖c‖ ((b2 * trustRegionRadius) / ‖A⁺‖) ≤ ‖c‖ := min_le_left _ _
      _ = ‖c‖ - ‖cdtConstraintResidual c A d‖ := by rw [hResidual_zero, sub_zero]
  · have hlt : b2 * trustRegionRadius < ‖(A⁺).transpose.toEuclideanLin c‖ :=
      lt_of_not_ge hcase
    let α : ℝ := (b2 * trustRegionRadius) / ‖(A⁺).transpose.toEuclideanLin c‖
    have hleftInv : A⁺ * A = 1 :=
      pseudoinverse_mul_self_of_fullColumnRank A hA_fullColumnRank
    have hnum_nonneg : 0 ≤ b2 * trustRegionRadius :=
      mul_nonneg h_b2 h_trustRegionRadius
    have hdenom_pos : 0 < ‖(A⁺).transpose.toEuclideanLin c‖ :=
      lt_of_le_of_lt hnum_nonneg hlt
    have hα_nonneg : 0 ≤ α := by
      exact div_nonneg hnum_nonneg hdenom_pos.le
    have hα_lt_one : α < 1 := by
      simpa [α] using (div_lt_one hdenom_pos).2 hlt
    have hone_sub_nonneg : 0 ≤ 1 - α := by
      linarith
    have hSectionCorrectionRaw := hSmallRadius hlt
    have hSectionCorrectionNorm :
        ‖c -
            A.transpose.toEuclideanLin
              (((b2 * trustRegionRadius) / ‖(A⁺).transpose.toEuclideanLin c‖) •
                (A⁺).transpose.toEuclideanLin c)‖ =
          ‖(1 - α) • c‖ := by
      -- Rewrite the Section 13.3 correction into the simple scalar form `(1 - α) • c`.
      calc
        ‖c -
            A.transpose.toEuclideanLin
              (((b2 * trustRegionRadius) / ‖(A⁺).transpose.toEuclideanLin c‖) •
                (A⁺).transpose.toEuclideanLin c)‖
            =
              ‖c - A.transpose.toEuclideanLin (α • (A⁺).transpose.toEuclideanLin c)‖ := by
                simp [α]
        _ = ‖(1 - α) • c‖ := by
              rw [scaledPseudoinverseCorrection_eq_smul c A α hleftInv]
    have hSectionCorrection : ξ ≤ ‖(1 - α) • c‖ := by
      rw [hSectionCorrectionNorm] at hSectionCorrectionRaw
      exact hSectionCorrectionRaw
    have hResidual_le_scaled : ‖cdtConstraintResidual c A d‖ ≤ ‖(1 - α) • c‖ :=
      le_trans hConstraintCondition hSectionCorrection
    have hnorm_scaled : ‖(1 - α) • c‖ = (1 - α) * ‖c‖ := by
      rw [norm_smul, Real.norm_of_nonneg hone_sub_nonneg]
    have hdifference_eq : ‖c‖ - ‖(1 - α) • c‖ = α * ‖c‖ := by
      rw [hnorm_scaled]
      nlinarith [norm_nonneg c]
    have hnorm_apply :
        ‖(A⁺).transpose.toEuclideanLin c‖ ≤ ‖A⁺‖ * ‖c‖ :=
      pseudoinverseTranspose_apply_norm_le A c
    have hc_ne : ‖c‖ ≠ 0 := by
      intro hc_zero
      have hdenom_le_zero : ‖(A⁺).transpose.toEuclideanLin c‖ ≤ 0 := by
        simpa [hc_zero] using hnorm_apply
      exact not_lt_of_ge hdenom_le_zero hdenom_pos
    have hAplus_ne : ‖A⁺‖ ≠ 0 := by
      intro hAplus_zero
      have hdenom_le_zero : ‖(A⁺).transpose.toEuclideanLin c‖ ≤ 0 := by
        simpa [hAplus_zero] using hnorm_apply
      exact not_lt_of_ge hdenom_le_zero hdenom_pos
    have hAplus_pos : 0 < ‖A⁺‖ :=
      lt_of_le_of_ne (norm_nonneg _) hAplus_ne.symm
    have hα_mul :
        α * ‖(A⁺).transpose.toEuclideanLin c‖ = b2 * trustRegionRadius := by
      -- Clear the positive denominator once to recover the source scaling numerator.
      have hdenom_ne : ‖(A⁺).transpose.toEuclideanLin c‖ ≠ 0 := ne_of_gt hdenom_pos
      dsimp [α]
      field_simp [α, hdenom_ne]
    have hLowerScaled :
        (b2 * trustRegionRadius) / ‖A⁺‖ ≤ α * ‖c‖ := by
      rw [div_le_iff₀ hAplus_pos]
      calc
        b2 * trustRegionRadius
            = α * ‖(A⁺).transpose.toEuclideanLin c‖ := hα_mul.symm
        _ ≤ α * (‖A⁺‖ * ‖c‖) := by
            gcongr
        _ = α * ‖c‖ * ‖A⁺‖ := by ring
    have hResidualDifference :
        ‖c‖ - ‖(1 - α) • c‖ ≤ ‖c‖ - ‖cdtConstraintResidual c A d‖ :=
      sub_le_sub_left hResidual_le_scaled ‖c‖
    exact le_trans (min_le_right _ _)
      (le_trans (by
        calc
          (b2 * trustRegionRadius) / ‖A⁺‖ ≤ α * ‖c‖ := hLowerScaled
          _ = ‖c‖ - ‖(1 - α) • c‖ := hdifference_eq.symm)
        hResidualDifference)

/-- Helper for Chapter13 Lemma 13.6.4: under full column rank, the Powell-Yuan hat direction is
the transpose-pseudoinverse image of the residual difference
`(c + Aᵀ d) - c = Aᵀ d`. -/
private lemma hatDirection_eq_pseudoinverseTranspose_constraintResidualDiff
    (A : Jacobian) (c : ConstraintPoint) (d : Point) :
    powellYuanHatDirection (P̄[A]) d =
      (A⁺).transpose.toEuclideanLin (cdtConstraintResidual c A d - c) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  have hdBar_zero : Matrix.toEuclideanLin A.transpose dBar = 0 := by
    -- The tangential projected step lies in the orthogonal complement of `range(A)`.
    apply orthogonalComplement_eq_zero_under_transpose (A := A)
    simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
  have hHat_image :
      Matrix.toEuclideanLin A.transpose dHat =
        Matrix.toEuclideanLin A.transpose d := by
    -- Insert the vanishing tangential part into the transpose image.
    calc
      Matrix.toEuclideanLin A.transpose dHat
          = Matrix.toEuclideanLin A.transpose dHat +
              Matrix.toEuclideanLin A.transpose dBar := by
                rw [hdBar_zero, add_zero]
      _ = Matrix.toEuclideanLin A.transpose (dHat + dBar) := by
            rw [LinearMap.map_add]
      _ = Matrix.toEuclideanLin A.transpose d := by
            rw [hatDirection_add_projectedDirection]
  have hprojectionMap :
      Matrix.toEuclideanLin (A * A⁺) =
        A.toEuclideanLin.range.subtypeL ∘ₗ
          A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap := by
    -- The matrix `A A⁺` acts as the orthogonal projection onto `range(A)`.
    ext u i
    change (Matrix.toEuclideanLin (A * A⁺) u) i =
      (A.toEuclideanLin.range.subtypeL
        (A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap u)) i
    calc
      (Matrix.toEuclideanLin (A * A⁺) u) i
          = (A.toEuclideanLin (Matrix.pseudoinverseMulVec A u)) i := by
              rw [toEuclideanLin_mul_apply]
              rfl
      _ = ((A.toEuclideanLin.range.orthogonalProjectionOnto u : A.toEuclideanLin.range) : Point) i := by
            simpa using congrArg (fun v : Point ↦ v i)
              (realToEuclideanLin_pseudoinverseMulVec A u)
      _ = (A.toEuclideanLin.range.subtypeL
            (A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap u)) i := by
            rfl
  have hprojectionSelfAdjoint :
      LinearMap.adjoint (Matrix.toEuclideanLin (A * A⁺)) =
        Matrix.toEuclideanLin (A * A⁺) := by
    -- Orthogonal projection onto a closed subspace is self-adjoint.
    let P : Point →ₗ[ℝ] Point :=
      A.toEuclideanLin.range.subtypeL ∘ₗ
        A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap
    have hPadj : P = LinearMap.adjoint P := by
      refine (LinearMap.eq_adjoint_iff P P).2 ?_
      intro x y
      calc
        inner ℝ
            (((A.toEuclideanLin.range.orthogonalProjectionOnto x :
              A.toEuclideanLin.range) : Point))
            y
            =
          inner ℝ
            (((A.toEuclideanLin.range.orthogonalProjectionOnto x :
              A.toEuclideanLin.range) : Point))
            (((A.toEuclideanLin.range.orthogonalProjectionOnto y :
              A.toEuclideanLin.range) : Point)) := by
                exact
                  (A.toEuclideanLin.range.inner_orthogonalProjectionOnto_eq_of_mem_left
                    (A.toEuclideanLin.range.orthogonalProjectionOnto x)
                    y).symm
        _ = inner ℝ x
              (((A.toEuclideanLin.range.orthogonalProjectionOnto y :
                A.toEuclideanLin.range) : Point)) := by
              exact
                A.toEuclideanLin.range.inner_orthogonalProjectionOnto_eq_of_mem_right
                  (A.toEuclideanLin.range.orthogonalProjectionOnto y)
                  x
    rw [hprojectionMap, show LinearMap.adjoint P = P by exact hPadj.symm]
  have hAAplus_fix :
      Matrix.toEuclideanLin (A * A⁺) dHat = dHat := by
    -- The range projection fixes vectors that already lie in `range(A)`.
    have hfix :
        A.toEuclideanLin.range.orthogonalProjectionOnto dHat =
          ⟨dHat, hatDirection_mem_range (A := A) (d := d)⟩ := by
      simpa using
        A.toEuclideanLin.range.orthogonalProjectionOnto_mem_subspace_eq_self
          ⟨dHat, hatDirection_mem_range (A := A) (d := d)⟩
    calc
      Matrix.toEuclideanLin (A * A⁺) dHat
          = A.toEuclideanLin.range.orthogonalProjectionOnto dHat := by
              rw [hprojectionMap]
              rfl
      _ = dHat := by
            exact congrArg Subtype.val hfix
  -- Rewrite `d̂_k` through the self-adjoint range projection `A A⁺`.
  calc
    powellYuanHatDirection (P̄[A]) d
        = (A⁺).transpose.toEuclideanLin (Matrix.toEuclideanLin A.transpose dHat) := by
            dsimp [dHat]
            rw [← toEuclideanLin_mul_apply]
            rw [← Matrix.transpose_mul]
            rw [show Matrix.toEuclideanLin ((A * A⁺).transpose) =
                LinearMap.adjoint (Matrix.toEuclideanLin (A * A⁺)) by
                  simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A * A⁺))]
            rw [hprojectionSelfAdjoint]
            simpa [dHat] using hAAplus_fix.symm
    _ = (A⁺).transpose.toEuclideanLin (Matrix.toEuclideanLin A.transpose d) := by
          rw [hHat_image]
    _ = (A⁺).transpose.toEuclideanLin (cdtConstraintResidual c A d - c) := by
          congr 1
          simp [cdtConstraintResidual]

/-- Helper for Chapter13 Lemma 13.6.4: if the linearized residual is no larger than `‖c‖`, then
the source hat-direction estimate `(13.6.21)` follows from the pseudoinverse bound. -/
private lemma hatDirection_norm_le_two_mul_pseudoinverse_mul_constraintNorm
    (A : Jacobian) (c : ConstraintPoint) (d : Point)
    (hres : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖) :
    ‖powellYuanHatDirection (P̄[A]) d‖ ≤ 2 * ‖A⁺‖ * ‖c‖ := by
  -- Rewrite `d̂_k` through the residual difference and apply the operator-norm estimate.
  rw [hatDirection_eq_pseudoinverseTranspose_constraintResidualDiff
    (A := A) (c := c) (d := d)]
  calc
    ‖(A⁺).transpose.toEuclideanLin (cdtConstraintResidual c A d - c)‖
        ≤ ‖A⁺‖ * ‖cdtConstraintResidual c A d - c‖ :=
          pseudoinverseTranspose_apply_norm_le
            (A := A)
            (c := cdtConstraintResidual c A d - c)
    _ ≤ ‖A⁺‖ * (‖cdtConstraintResidual c A d‖ + ‖c‖) := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ ‖A⁺‖ * (2 * ‖c‖) := by
          gcongr
          linarith [hres, norm_nonneg c]
    _ = 2 * ‖A⁺‖ * ‖c‖ := by ring

/-- Helper for Chapter13 Lemma 13.6.4: translating the CDT objective from the normal component
`d̂_k` to `d̂_k + s` isolates the half-shifted linear term together with the mixed Hessian term
that remains without a symmetry hypothesis on `B_k`. -/
private lemma cdtObjective_hatDirection_add_eq_halfShiftedModel
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d s : Point) :
    cdtObjective B g (powellYuanHatDirection (P̄[A]) d + s) =
      cdtObjective B g (powellYuanHatDirection (P̄[A]) d) +
        inner ℝ
          (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))
          s +
        (1 / 2 : ℝ) *
          inner ℝ (powellYuanHatDirection (P̄[A]) d) (Matrix.toEuclideanLin B s) +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  have h :
      cdtObjective B g (dHat + s) =
        cdtObjective B g dHat +
          inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) s +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
          (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) := by
    -- Expand the quadratic model at `d̂_k` and collect the half-shifted linear term explicitly.
    unfold cdtObjective
    simp only [one_div, inner_add_left, inner_add_right, inner_smul_left, LinearMap.map_add]
    rw [real_inner_comm s (Matrix.toEuclideanLin B dHat)]
    simp
    ring
  simpa [dHat] using h

/-- Helper for Chapter13 Lemma 13.6.4: specializing the translated objective formula to the
actual step `d_k = d̂_k + P̄_k d_k` rewrites the Step-2 objective at `d_k` in the normalized
Powell-Yuan coordinates used in the source proof. -/
private lemma cdtObjective_eq_hatDirectionObjective_add_halfShiftedModel
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d : Point) :
    cdtObjective B g d =
      cdtObjective B g (powellYuanHatDirection (P̄[A]) d) +
        inner ℝ
          (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))
          (Matrix.toEuclideanLin (P̄[A]) d) +
        (1 / 2 : ℝ) *
          inner ℝ (powellYuanHatDirection (P̄[A]) d)
            (Matrix.toEuclideanLin B (Matrix.toEuclideanLin (P̄[A]) d)) +
        (1 / 2 : ℝ) *
          inner ℝ (Matrix.toEuclideanLin (P̄[A]) d)
            (Matrix.toEuclideanLin B (Matrix.toEuclideanLin (P̄[A]) d)) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  have hdecomp : dHat + dBar = d := by
    -- Reuse the normal-plus-tangential decomposition before specializing the model formula.
    simpa [dHat, dBar] using hatDirection_add_projectedDirection (A := A) (d := d)
  -- Replace `d_k` by `d̂_k + P̄_k d_k` before invoking the translated objective identity.
  calc
    cdtObjective B g d = cdtObjective B g (dHat + dBar) := by
      rw [hdecomp]
    _ =
        cdtObjective B g dHat +
          inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
      simpa [dHat, dBar] using
        (cdtObjective_hatDirection_add_eq_halfShiftedModel
          (B := B)
          (g := g)
          (A := A)
          (d := d)
          (s := dBar))

/-- Helper for Chapter13 Lemma 13.6.4: the exact half-shifted owner is the ordinary quadratic
model for the symmetrized Hessian `((1 / 2) • (B + Bᵀ))`. -/
private lemma halfShiftedModel_eq_symmetrizedQuadratic
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d s : Point) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let Bsym : HessianApproximation := (1 / 2 : ℝ) • (B + B.transpose)
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) s +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) =
      inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) s +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let Bsym : HessianApproximation := (1 / 2 : ℝ) • (B + B.transpose)
  have htranspose_apply :
      Matrix.toEuclideanLin B.transpose = LinearMap.adjoint (Matrix.toEuclideanLin B) := by
    -- Rewrite the transpose action as the adjoint of the original matrix action.
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := B))
  have htranspose_pair :
      inner ℝ (Matrix.toEuclideanLin B.transpose dHat) s =
        inner ℝ dHat (Matrix.toEuclideanLin B s) := by
    -- The transpose term is exactly the adjoint pairing.
    rw [htranspose_apply]
    exact LinearMap.adjoint_inner_left (Matrix.toEuclideanLin B) s dHat
  have htranspose_quadratic :
      inner ℝ s (Matrix.toEuclideanLin B.transpose s) =
        inner ℝ s (Matrix.toEuclideanLin B s) := by
    -- On a single vector, the transpose contributes the same quadratic form.
    rw [htranspose_apply]
    simpa [real_inner_comm] using
      (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin B) s s)
  have hsymPair :
      inner ℝ (Matrix.toEuclideanLin Bsym dHat) s =
        (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) s +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) := by
    -- Expand the symmetrized Hessian on the mixed pairing once.
    dsimp [Bsym]
    calc
      inner ℝ (Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) dHat) s
          =
        inner ℝ
          ((1 / 2 : ℝ) •
            (Matrix.toEuclideanLin B dHat + Matrix.toEuclideanLin B.transpose dHat))
          s := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) s +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) := by
            rw [inner_smul_left, inner_add_left, htranspose_pair]
            norm_num
            ring
  have hsymQuadratic :
      inner ℝ s (Matrix.toEuclideanLin Bsym s) = inner ℝ s (Matrix.toEuclideanLin B s) := by
    -- The quadratic form is unchanged by symmetrization.
    dsimp [Bsym]
    calc
      inner ℝ s (Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) s)
          =
        inner ℝ s
          ((1 / 2 : ℝ) •
            (Matrix.toEuclideanLin B s + Matrix.toEuclideanLin B.transpose s)) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = inner ℝ s (Matrix.toEuclideanLin B s) := by
            rw [inner_smul_right, inner_add_right, htranspose_quadratic]
            norm_num
            ring
  -- Expand the symmetrized Hessian once and collect the matching half-shifted terms.
  calc
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) s +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s)
      = inner ℝ g s +
          (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) s +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B s) +
          (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin B s) := by
            rw [inner_add_left, inner_smul_left]
            norm_num
    _ = inner ℝ g s +
          inner ℝ (Matrix.toEuclideanLin Bsym dHat) s +
          (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) := by
            rw [hsymPair, hsymQuadratic]
            ring
    _ = inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) s +
          (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) := by
            rw [inner_add_left]

/-- Helper for Chapter13 Lemma 13.6.4: the sigma-update denominator dominates
`‖c‖ * t` whenever `t` is bounded by the residual decrease `‖c‖ - ‖c + Aᵀ d‖`. -/
private lemma sigmaConstraintTerm_le_sigmaUpdateDenominator
    (σ : ℝ) (c : ConstraintPoint) (A : Jacobian) (d : Point) (t : ℝ)
    (hσ : 0 ≤ σ)
    (ht : t ≤ ‖c‖ - ‖cdtConstraintResidual c A d‖)
    (hres : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖) :
    (σ / 2 : ℝ) * ‖c‖ * t ≤
      (σ / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d := by
  -- Expand the denominator once and compare the two scalar expressions directly.
  rw [powellYuanSigmaUpdateDenominator_eq]
  have hsigmaHalf_nonneg : 0 ≤ σ / 2 := by
    nlinarith
  have hstep :
      (σ / 2 : ℝ) * ‖c‖ * t ≤
        (σ / 2 : ℝ) * ‖c‖ * (‖c‖ - ‖cdtConstraintResidual c A d‖) := by
    gcongr
  have hcore :
      ‖c‖ * (‖c‖ - ‖cdtConstraintResidual c A d‖) ≤
        ‖c‖ ^ (2 : ℕ) - ‖cdtConstraintResidual c A d‖ ^ (2 : ℕ) := by
    nlinarith [hres, norm_nonneg c, norm_nonneg (cdtConstraintResidual c A d)]
  calc
    (σ / 2 : ℝ) * ‖c‖ * t
        ≤ (σ / 2 : ℝ) * ‖c‖ * (‖c‖ - ‖cdtConstraintResidual c A d‖) := hstep
    _ = (σ / 2 : ℝ) * (‖c‖ * (‖c‖ - ‖cdtConstraintResidual c A d‖)) := by ring
    _ ≤ (σ / 2 : ℝ) * (‖c‖ ^ (2 : ℕ) - ‖cdtConstraintResidual c A d‖ ^ (2 : ℕ)) := by
          gcongr

/-- Helper for Chapter13 Lemma 13.6.4: comparing the Step-2 minimizer with the feasible
competitor `d̂_k` shows that the normalized half-shifted objective contribution of `P̄_k d_k`
is nonpositive. -/
private lemma projectedDirection_halfShiftedModel_nonpos
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) ≤
      0 := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  have hHatFeasible :
      dHat ∈ cdtFeasibleSet Δ ξ c A := by
    -- Use the explicit projected Cauchy trial at the zero scalar parameter.
    have hzero :
        dHat - ((0 / ‖P̄ḡ[g, B, A, d]‖ : ℝ) • P̄ḡ[g, B, A, d]) ∈
          cdtFeasibleSet Δ ξ c A := by
      simpa [dHat] using
        projectedCauchyTrial_mem_cdtFeasibleSet
          (g := g)
          (B := B)
          (A := A)
          (c := c)
          (Δ := Δ)
          (ξ := ξ)
          (d := d)
          hsol
          (t := 0)
          (by norm_num)
          (by
            rw [powellYuanReducedTrustRegionRadius_eq]
            exact Real.sqrt_nonneg _)
    simpa using hzero
  have hcompare :
      cdtObjective B g d ≤ cdtObjective B g dHat :=
    cdtObjective_le_of_isCdtSolution
      (B := B)
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      (s := dHat)
      hsol
      hHatFeasible
  have hrewrite :
      cdtObjective B g d =
        cdtObjective B g dHat +
          (inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)) := by
    -- Rewrite the actual Step-2 objective in the normalized `d̂_k + P̄_k d_k` coordinates.
    simpa [dHat, dBar, add_assoc] using
      cdtObjective_eq_hatDirectionObjective_add_halfShiftedModel
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  linarith [hcompare, hrewrite]

/-- Helper for Chapter13 Lemma 13.6.4: comparing the Step-2 minimizer with the explicit
projected Cauchy ray packages the exact half-shifted-model inequality needed for the theorem
tail. -/
private lemma projectedTrialComparison_halfShifted
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d)
    {t : ℝ} (ht_nonneg : 0 ≤ t) (ht_le : t ≤ Δ̄[Δ, A, d]) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) ≤
      -(t * ‖pgrad‖⁻¹ * inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad) +
        (t * ‖pgrad‖⁻¹ * inner ℝ dHat (Matrix.toEuclideanLin B pgrad)) * (-1 / 2 : ℝ) +
        (t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
            inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)) * (1 / 2 : ℝ) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let α : ℝ := t / ‖pgrad‖
  let trial := dHat - α • pgrad
  have htrialFeasible :
      trial ∈ cdtFeasibleSet Δ ξ c A := by
    -- The projected Cauchy ray stays in the Step-2 feasible set up to the reduced radius.
    simpa [trial, dHat, pgrad, α] using
      projectedCauchyTrial_mem_cdtFeasibleSet
        (g := g)
        (B := B)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        ht_nonneg
        ht_le
  have hcompare :
      cdtObjective B g d ≤ cdtObjective B g trial :=
    cdtObjective_le_of_isCdtSolution
      (B := B)
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      (s := trial)
      hsol
      htrialFeasible
  have hleft :
      cdtObjective B g d =
        cdtObjective B g dHat +
          (inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)) := by
    -- Normalize the actual Step-2 objective once in the `d̂_k + P̄_k d_k` coordinates.
    simpa [dHat, dBar, add_assoc] using
      cdtObjective_eq_hatDirectionObjective_add_halfShiftedModel
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hright :
      cdtObjective B g trial =
        -(t * ‖pgrad‖⁻¹ * inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad) +
          (t * ‖pgrad‖⁻¹ * inner ℝ dHat (Matrix.toEuclideanLin B pgrad)) * (-1 / 2 : ℝ) +
          (t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
              inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)) * (1 / 2 : ℝ) +
          cdtObjective B g dHat := by
    -- Rewrite the trial objective by taking `s = -α • P̄_k ḡ_k` in the translated model.
    have htrialRewrite :=
      cdtObjective_hatDirection_add_eq_halfShiftedModel
        (B := B)
        (g := g)
        (A := A)
        (d := d)
        (s := -α • pgrad)
    dsimp [trial, dHat, pgrad, α] at htrialRewrite
    simp [inner_smul_left, inner_smul_right] at htrialRewrite
    ring_nf at htrialRewrite ⊢
    exact htrialRewrite
  -- Cancel the common `cdtObjective B g dHat` term after unfolding the local stage names.
  simpa [dHat, dBar, pgrad] using
    (show
      inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) ≤
        -(t * ‖pgrad‖⁻¹ * inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad) +
          (t * ‖pgrad‖⁻¹ * inner ℝ dHat (Matrix.toEuclideanLin B pgrad)) * (-1 / 2 : ℝ) +
          (t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
              inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)) * (1 / 2 : ℝ) from by
        linarith [hcompare, hleft, hright])

/-- Helper for Chapter13 Lemma 13.6.4: the tangential projected direction `P̄_k d_k` is a
norm contraction of the original step `d_k`. -/
private lemma projectedDirection_norm_le_stepNorm
    (A : Jacobian) (d : Point) :
    ‖Matrix.toEuclideanLin (P̄[A]) d‖ ≤ ‖d‖ := by
  -- Rewrite the projector complement as the orthogonal-complement projection and use its
  -- operator-norm contraction.
  rw [projectedDirection_eq_sub_rangeProjection]
  have hproj :
      d - A.toEuclideanLin.range.orthogonalProjectionOnto d =
        A.toEuclideanLin.rangeᗮ.starProjection d := by
    -- The orthogonal-complement projection is exactly `1 - proj_range`.
    simp [Submodule.starProjection_orthogonal', one_apply_eq_self, sub_apply]
  rw [hproj]
  simpa using
    (Submodule.norm_starProjection_apply_le (K := A.toEuclideanLin.rangeᗮ) d)

/-- Helper for Chapter13 Lemma 13.6.4: the normal hat direction `d̂_k` is also a norm
contraction of the original step `d_k`. -/
private lemma hatDirection_norm_le_stepNorm
    (A : Jacobian) (d : Point) :
    ‖powellYuanHatDirection (P̄[A]) d‖ ≤ ‖d‖ := by
  -- Rewrite `d̂_k` as the range projection of `d_k` and use the standard projection
  -- contraction estimate.
  rw [hatDirection_eq_rangeProjection]
  simpa using
    (Submodule.norm_orthogonalProjectionOnto_apply_le (K := A.toEuclideanLin.range) d)

/-- Helper for Chapter13 Lemma 13.6.4: the quadratic ray term in the projected Cauchy comparison
is bounded by the standard quarter-factor once `t ≤ ‖P̄ḡ[g, B, A, d]‖ / (2 ‖B‖)`. -/
private lemma projectedBarGradientQuadraticTerm_leQuarter
    (B : HessianApproximation) (pgrad : Point) (t : ℝ)
    (ht_nonneg : 0 ≤ t)
    (ht_le : t ≤ ‖pgrad‖ / (2 * ‖B‖)) :
    (t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
        inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)) * (1 / 2 : ℝ) ≤
      (1 / 4 : ℝ) * ‖pgrad‖ * t := by
  by_cases hpgrad : pgrad = 0
  · have ht_nonpos : t ≤ 0 := by
      rw [hpgrad] at ht_le
      simpa using ht_le
    have ht_zero : t = 0 := le_antisymm ht_nonpos ht_nonneg
    -- The zero projected-gradient branch collapses both sides to zero.
    simp [hpgrad, ht_zero]
  · by_cases hB : ‖B‖ = 0
    · have ht_nonpos : t ≤ 0 := by
        rw [hB] at ht_le
        simpa using ht_le
      have ht_zero : t = 0 := le_antisymm ht_nonpos ht_nonneg
      -- The zero-curvature branch also forces the trial length to vanish.
      simp [ht_zero]
    · have hpgrad_norm_pos : 0 < ‖pgrad‖ := norm_pos_iff.mpr hpgrad
      have hB_ne0 : 0 ≠ ‖B‖ := by
        intro h0
        exact hB h0.symm
      have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg _) hB_ne0
      have hinner_abs :
          |inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)| ≤
            ‖pgrad‖ * ‖Matrix.toEuclideanLin B pgrad‖ := by
        -- First bound the quadratic form by the norm product.
        simpa using abs_real_inner_le_norm pgrad (Matrix.toEuclideanLin B pgrad)
      have hmulvec : ‖Matrix.toEuclideanLin B pgrad‖ ≤ ‖B‖ * ‖pgrad‖ := by
        -- Then apply the matrix operator-norm estimate to `B pgrad`.
        simpa [Matrix.toLpLin_apply] using
          (Matrix.l2_opNorm_mulVec (A := B) pgrad)
      have hinner :
          inner ℝ pgrad (Matrix.toEuclideanLin B pgrad) ≤ ‖B‖ * (‖pgrad‖ ^ (2 : ℕ)) := by
        have h1 :
            inner ℝ pgrad (Matrix.toEuclideanLin B pgrad) ≤
              |inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)| := by
          exact le_abs_self _
        have h2 :
            |inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)| ≤
              ‖pgrad‖ * (‖B‖ * ‖pgrad‖) := by
          exact le_trans hinner_abs (by gcongr)
        have h3 :
            ‖pgrad‖ * (‖B‖ * ‖pgrad‖) = ‖B‖ * (‖pgrad‖ ^ (2 : ℕ)) := by
          ring
        exact le_trans h1 (h2.trans_eq h3)
      have hquad :
          t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
              inner ℝ pgrad (Matrix.toEuclideanLin B pgrad) ≤
            t ^ (2 : ℕ) * ‖B‖ := by
        -- Cancel the positive `‖pgrad‖²` denominator after pushing in the quadratic-form bound.
        calc
          t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
              inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)
              ≤ t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
                  (‖B‖ * (‖pgrad‖ ^ (2 : ℕ))) := by
                    gcongr
          _ = t ^ (2 : ℕ) * ‖B‖ := by
                field_simp [pow_two, hpgrad_norm_pos.ne']
      have hmul : t * (2 * ‖B‖) ≤ ‖pgrad‖ := by
        -- Convert the Cauchy-step cap into a linear inequality with no divisions.
        exact (le_div_iff₀ (by positivity)).mp ht_le
      have hstep : t ^ (2 : ℕ) * ‖B‖ ≤ (1 / 2 : ℝ) * ‖pgrad‖ * t := by
        nlinarith [hmul, ht_nonneg, hB_pos]
      nlinarith [hquad, hstep]

/-- Helper for Chapter13 Lemma 13.6.4: subtracting the stage multiplier image from the shifted
gradient `ḡ_k` gives exactly the projected shifted gradient `P̄_k ḡ_k`. -/
private lemma barGradient_sub_stageMultiplier_eq_projectedBarGradient
    (g : Point) (B : HessianApproximation) (A : Jacobian) (d : Point) :
    ḡ[g, B, A, d] - Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d) =
      P̄ḡ[g, B, A, d] := by
  -- Rewrite `λ_k = A_k⁺ ḡ_k` and collapse `ḡ_k - A_k A_k⁺ ḡ_k` to `P̄_k ḡ_k`.
  rw [powellYuanStageMultiplier_eq, powellYuanProjectedBarGradient_eq, powellYuanProjector_eq]
  calc
    ḡ[g, B, A, d] - Matrix.toEuclideanLin A (Matrix.toEuclideanLin A⁺ (ḡ[g, B, A, d]))
        = ḡ[g, B, A, d] - Matrix.toEuclideanLin (A * A⁺) (ḡ[g, B, A, d]) := by
            rw [← toEuclideanLin_mul_apply]
    _ = Matrix.toEuclideanLin ((1 : HessianApproximation) - A * A⁺) (ḡ[g, B, A, d]) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Helper for Chapter13 Lemma 13.6.4: the exact predicted-reduction core is the projected
shifted-gradient pairing minus the single explicit `B_k d̂_k` error term. -/
private lemma predictedReductionCore_eq_projectedBarGradientPairing_sub_hatError
    (g : Point) (B : HessianApproximation) (A : Jacobian) (d : Point) :
    let lam := powellYuanStageMultiplier g B A d
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    (inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
        (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) =
      inner ℝ pgrad dBar -
        (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) := by
  let lam := powellYuanStageMultiplier g B A d
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  have hshifted :
      g - Matrix.toEuclideanLin A lam =
        pgrad - Matrix.toEuclideanLin B dHat := by
    -- Route correction: rewrite the multiplier term through the exact projector identity first,
    -- instead of trying to massage the theorem core directly into the half-shifted owner.
    calc
      g - Matrix.toEuclideanLin A lam
          = (ḡ[g, B, A, d] - Matrix.toEuclideanLin A lam) -
              Matrix.toEuclideanLin B dHat := by
                simp [dHat, powellYuanBarGradient_eq, sub_eq_add_neg, add_assoc, add_left_comm,
                  add_comm]
      _ = pgrad - Matrix.toEuclideanLin B dHat := by
            simpa [lam, dHat, pgrad] using
              congrArg
                (fun u : Point ↦ u - Matrix.toEuclideanLin B dHat)
                (barGradient_sub_stageMultiplier_eq_projectedBarGradient
                  (g := g) (B := B) (A := A) (d := d))
  have hpgrad_dHat :
      inner ℝ pgrad dHat = 0 := by
    -- The projected shifted gradient lies in `range(A)ᗮ`, while `d̂_k` lies in `range(A)`.
    simpa [dHat, pgrad, real_inner_comm] using
      hatDirection_inner_projectedBarGradient_eq_zero (g := g) (B := B) (A := A) (d := d)
  have hdecomp : d = dHat + dBar := by
    -- Split the step into its normal and tangential projector components.
    simpa [dHat, dBar] using
      (hatDirection_add_projectedDirection (A := A) (d := d)).symm
  -- Rewrite the theorem core to the projected shifted-gradient pairing and isolate the
  -- absorbable `B_k d̂_k` term.
  calc
    (inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
        (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat)
      = inner ℝ (pgrad - Matrix.toEuclideanLin B dHat) d +
          (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) := by
            rw [hshifted]
    _ = inner ℝ pgrad d - inner ℝ (Matrix.toEuclideanLin B dHat) d +
          (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) := by
            rw [inner_sub_left]
    _ = inner ℝ pgrad d - (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) := by
          rw [real_inner_comm (Matrix.toEuclideanLin B dHat) d]
          ring
    _ = inner ℝ pgrad (dHat + dBar) - (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) := by
          rw [hdecomp]
    _ = inner ℝ pgrad dBar - (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) := by
          rw [inner_add_right, hpgrad_dHat, zero_add]

/-- Helper for Chapter13 Lemma 13.6.4: the remaining scalar blocker is a projected Cauchy
decrease bound directly on `⟪P̄_k ḡ_k, P̄_k d_k⟫`. -/
private lemma projectedHalfShiftedOwner_normal_form
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d : Point) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) =
      inner ℝ pgrad dBar +
        (1 / 2 : ℝ) *
          (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
            inner ℝ (Matrix.toEuclideanLin B dHat) dBar) +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  have hdBar_orth :
      dBar ∈ A.toEuclideanLin.rangeᗮ := by
    -- The tangential step lies in the orthogonal complement of `range(A)`.
    simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
  have hlam :
      inner ℝ (Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d)) dBar = 0 := by
    -- The stage-multiplier image lives in `range(A)`, so it is orthogonal to `dBar`.
    have horth :
        inner ℝ dBar (Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d)) = 0 := by
      exact (Submodule.mem_orthogonal' _ _).1 hdBar_orth _ ⟨powellYuanStageMultiplier g B A d, rfl⟩
    simpa [real_inner_comm] using horth
  have hpgrad :
      inner ℝ pgrad dBar =
        inner ℝ g dBar + inner ℝ (Matrix.toEuclideanLin B dHat) dBar := by
    -- Rewrite the projected shifted gradient through `ḡ_k - A_k λ_k` and remove the range term.
    calc
      inner ℝ pgrad dBar =
          inner ℝ
            (ḡ[g, B, A, d] - Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d))
            dBar := by
              rw [barGradient_sub_stageMultiplier_eq_projectedBarGradient
                (g := g) (B := B) (A := A) (d := d)]
      _ = inner ℝ (ḡ[g, B, A, d]) dBar -
            inner ℝ (Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d)) dBar := by
            rw [inner_sub_left]
      _ = inner ℝ (ḡ[g, B, A, d]) dBar := by
            rw [hlam, sub_zero]
      _ = inner ℝ g dBar + inner ℝ (Matrix.toEuclideanLin B dHat) dBar := by
            rw [powellYuanBarGradient_eq, inner_add_left]
  -- Route correction: normalize the actual half-shifted owner through the exact projector
  -- identity for `pgrad`, instead of trying to compare the owner directly with the theorem tail.
  calc
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
      = inner ℝ g dBar +
          (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
            rw [inner_add_left, inner_smul_left]
            norm_num
    _ = inner ℝ pgrad dBar +
          (1 / 2 : ℝ) *
            (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
              inner ℝ (Matrix.toEuclideanLin B dHat) dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
            rw [hpgrad]
            ring

/-- Helper for Chapter13 Lemma 13.6.4: the symmetric-owner linear term is the projected shifted
gradient pairing plus the explicit skew correction. -/
private lemma projectedSymmetrizedLinear_eq_projectedBarGradient_add_skew
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d : Point) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar =
      inner ℝ pgrad dBar +
        (1 / 2 : ℝ) *
          (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
            inner ℝ (Matrix.toEuclideanLin B dHat) dBar) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  have hlam :
      inner ℝ (Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d)) dBar = 0 := by
    -- The multiplier image lies in `range(A)`, which stays orthogonal to `dBar`.
    have hdBar_orth :
        dBar ∈ A.toEuclideanLin.rangeᗮ := by
      simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
    have horth :
        inner ℝ dBar (Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d)) = 0 := by
      exact (Submodule.mem_orthogonal' _ _).1 hdBar_orth _
        ⟨powellYuanStageMultiplier g B A d, rfl⟩
    simpa [real_inner_comm] using horth
  have hpgrad :
      inner ℝ pgrad dBar =
        inner ℝ g dBar + inner ℝ (Matrix.toEuclideanLin B dHat) dBar := by
    -- Rewrite `pgrad` as `ḡ_k - A_k λ_k` and delete the range component against `dBar`.
    calc
      inner ℝ pgrad dBar =
          inner ℝ
            (ḡ[g, B, A, d] - Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d))
            dBar := by
              rw [barGradient_sub_stageMultiplier_eq_projectedBarGradient
                (g := g) (B := B) (A := A) (d := d)]
      _ = inner ℝ (ḡ[g, B, A, d]) dBar -
            inner ℝ (Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d)) dBar := by
            rw [inner_sub_left]
      _ = inner ℝ (ḡ[g, B, A, d]) dBar := by
            rw [hlam, sub_zero]
      _ = inner ℝ g dBar + inner ℝ (Matrix.toEuclideanLin B dHat) dBar := by
            rw [powellYuanBarGradient_eq, inner_add_left]
  have htranspose_apply :
      Matrix.toEuclideanLin B.transpose = LinearMap.adjoint (Matrix.toEuclideanLin B) := by
    -- The matrix transpose acts as the adjoint on the Euclidean carrier.
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := B))
  have htranspose_pair :
      inner ℝ (Matrix.toEuclideanLin B.transpose dHat) dBar =
        inner ℝ dHat (Matrix.toEuclideanLin B dBar) := by
    -- The transpose contribution is exactly the adjoint pairing.
    rw [htranspose_apply]
    exact LinearMap.adjoint_inner_left (Matrix.toEuclideanLin B) dBar dHat
  have hsym :
      inner ℝ (Matrix.toEuclideanLin Bsym dHat) dBar =
        (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) := by
    -- Expand the symmetrized Hessian into the average of `B` and `Bᵀ`.
    dsimp [Bsym]
    calc
      inner ℝ (Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) dHat) dBar
          =
        inner ℝ
          ((1 / 2 : ℝ) •
            (Matrix.toEuclideanLin B dHat + Matrix.toEuclideanLin B.transpose dHat))
          dBar := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) dBar +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) := by
            rw [inner_smul_left, inner_add_left, htranspose_pair]
            norm_num
            ring
  -- Normalize the symmetric owner linear term back to the theorem-facing `pgrad` plus skew form.
  calc
    inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar
      = inner ℝ g dBar + inner ℝ (Matrix.toEuclideanLin Bsym dHat) dBar := by
          rw [inner_add_left]
    _ = inner ℝ g dBar +
          (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) := by
            rw [hsym]
            ring
    _ = inner ℝ pgrad dBar +
          (1 / 2 : ℝ) *
            (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
              inner ℝ (Matrix.toEuclideanLin B dHat) dBar) := by
            rw [hpgrad]
            ring

/-- Helper for Chapter13 Lemma 13.6.4: specializing the projected trial comparison at the
canonical Cauchy scale rewrites the trial side into the explicit norm-square-plus-skew normal
form and absorbs the quadratic ray term into the quarter-factor estimate. -/
private lemma projectedHalfShiftedTrial_upperBound
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) ≤
      -(t * ‖pgrad‖⁻¹) *
          (‖pgrad‖ ^ (2 : ℕ) +
            (1 / 2 : ℝ) *
              (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
                inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)) +
        (1 / 4 : ℝ) * ‖pgrad‖ * t := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  have ht_nonneg : 0 ≤ t := by
    -- The Cauchy scale is the minimum of two nonnegative quantities.
    refine le_min ?_ ?_
    · rw [powellYuanReducedTrustRegionRadius_eq]
      exact Real.sqrt_nonneg _
    · exact div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  have ht_le_delta : t ≤ Δ̄[Δ, A, d] := min_le_left _ _
  have ht_le_curv : t ≤ ‖pgrad‖ / (2 * ‖B‖) := min_le_right _ _
  have htrial :=
    projectedTrialComparison_halfShifted
      (B := B)
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      hsol
      ht_nonneg
      ht_le_delta
  have hpair :
      inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad) =
        ‖pgrad‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) *
            (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
              inner ℝ (Matrix.toEuclideanLin B dHat) pgrad) := by
    -- This is the exact skew-aware pairing identity at the projected Cauchy direction.
    simpa [dHat, pgrad] using
      halfShiftedProjectedBarGradientPairing_eq_normSq_add_skewCorrection
        (g := g) (B := B) (A := A) (d := d)
  have hquad :
      (t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
          inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)) * (1 / 2 : ℝ) ≤
        (1 / 4 : ℝ) * ‖pgrad‖ * t := by
    -- The standard quarter-factor bound controls the quadratic ray term at the chosen scale.
    exact projectedBarGradientQuadraticTerm_leQuarter
      (B := B)
      (pgrad := pgrad)
      (t := t)
      ht_nonneg
      ht_le_curv
  have htrial' :
      inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) ≤
        -(t * ‖pgrad‖⁻¹) *
            (inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad +
              (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad)) +
          (t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
              inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)) * (1 / 2 : ℝ) := by
    -- First combine the two linear trial terms into one factor before rewriting the pairing.
    linarith
  -- Rewrite the specialized trial inequality into the scalar normal form used by the remaining
  -- Cauchy-decrease argument.
  calc
    inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
        (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
      ≤ -(t * ‖pgrad‖⁻¹) *
            (inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad +
              (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad)) +
          (t ^ (2 : ℕ) * (‖pgrad‖ ^ (2 : ℕ))⁻¹ *
              inner ℝ pgrad (Matrix.toEuclideanLin B pgrad)) * (1 / 2 : ℝ) := htrial'
    _ ≤ -(t * ‖pgrad‖⁻¹) *
            (‖pgrad‖ ^ (2 : ℕ) +
              (1 / 2 : ℝ) *
                (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
                  inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)) +
          (1 / 4 : ℝ) * ‖pgrad‖ * t := by
            rw [hpair]
            gcongr

/-- Helper for Chapter13 Lemma 13.6.4: the negative projected Cauchy trial rewrites to a
three-quarter decrease once the owner is put into the theorem-facing normal form. -/
private lemma projectedHalfShiftedTrial_threeQuarterDecrease
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    let skewBar :=
      (1 / 2 : ℝ) *
        (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
          inner ℝ (Matrix.toEuclideanLin B dHat) dBar)
    let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
    let skewRay :=
      (1 / 2 : ℝ) *
        (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
          inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
    (3 / 4 : ℝ) * ‖pgrad‖ * t ≤
      - inner ℝ pgrad dBar - (skewBar + quadBar + (t * ‖pgrad‖⁻¹) * skewRay) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  let skewBar :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
        inner ℝ (Matrix.toEuclideanLin B dHat) dBar)
  let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
  let skewRay :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
        inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
  have htrial :
      inner ℝ pgrad dBar + skewBar + quadBar ≤
        -(t * ‖pgrad‖⁻¹) * (‖pgrad‖ ^ (2 : ℕ) + skewRay) +
          (1 / 4 : ℝ) * ‖pgrad‖ * t := by
    -- Rewrite the exact projected-trial comparison through the theorem-facing owner normal form.
    have htrialRaw :=
      projectedHalfShiftedTrial_upperBound
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
    dsimp [dHat, dBar, pgrad, t, skewBar, quadBar, skewRay] at htrialRaw ⊢
    rw [projectedHalfShiftedOwner_normal_form (B := B) (g := g) (A := A) (d := d)] at htrialRaw
    exact htrialRaw
  have hscale :
      (t * ‖pgrad‖⁻¹) * (‖pgrad‖ ^ (2 : ℕ)) = t * ‖pgrad‖ := by
    -- The scalar factor simplifies to the expected Cauchy product, including the zero branch.
    by_cases hpgrad : pgrad = 0
    · simp [hpgrad]
    · have hpgrad_norm_ne : ‖pgrad‖ ≠ 0 := by
        exact norm_ne_zero_iff.mpr hpgrad
      field_simp [pow_two, hpgrad_norm_ne]
  have htrial' :
      inner ℝ pgrad dBar + skewBar + quadBar ≤
        -(t * ‖pgrad‖) - (t * ‖pgrad‖⁻¹) * skewRay +
          (1 / 4 : ℝ) * ‖pgrad‖ * t := by
    -- Separate the norm-square term from the ray-skew term before the final scalar rearrangement.
    calc
      inner ℝ pgrad dBar + skewBar + quadBar
        ≤ -(t * ‖pgrad‖⁻¹) * (‖pgrad‖ ^ (2 : ℕ) + skewRay) +
            (1 / 4 : ℝ) * ‖pgrad‖ * t := htrial
      _ = -(t * ‖pgrad‖) - (t * ‖pgrad‖⁻¹) * skewRay +
            (1 / 4 : ℝ) * ‖pgrad‖ * t := by
            calc
              -(t * ‖pgrad‖⁻¹) * (‖pgrad‖ ^ (2 : ℕ) + skewRay) +
                  (1 / 4 : ℝ) * ‖pgrad‖ * t
                  =
                -((t * ‖pgrad‖⁻¹) * (‖pgrad‖ ^ (2 : ℕ))) -
                    (t * ‖pgrad‖⁻¹) * skewRay +
                  (1 / 4 : ℝ) * ‖pgrad‖ * t := by
                    ring
              _ = -(t * ‖pgrad‖) - (t * ‖pgrad‖⁻¹) * skewRay +
                    (1 / 4 : ℝ) * ‖pgrad‖ * t := by
                      rw [hscale]
  -- Rearranging the normalized trial estimate exposes the desired three-quarter decrease.
  have hfinal :
      (3 / 4 : ℝ) * ‖pgrad‖ * t ≤
        - inner ℝ pgrad dBar - (skewBar + quadBar + (t * ‖pgrad‖⁻¹) * skewRay) := by
    linarith [htrial']
  simpa [dHat, dBar, pgrad, t, skewBar, quadBar, skewRay] using hfinal

/-- Helper for Chapter13 Lemma 13.6.4: the stronger source-style monotonicity from `d̄_k` back to
`0` rewrites directly into the theorem-facing half-shifted normal form
`⟪P̄_k ḡ_k, d̄_k⟫ + skewBar + 2 * quadBar ≤ 0`. -/
private lemma projectedReducedModelMonotoneToZero_normal_form
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let skewBar :=
      (1 / 2 : ℝ) *
        (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
          inner ℝ (Matrix.toEuclideanLin B dHat) dBar)
    let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
    inner ℝ pgrad dBar + skewBar + 2 * quadBar ≤ 0 := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let skewBar :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
        inner ℝ (Matrix.toEuclideanLin B dHat) dBar)
  let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
  have hmono :=
    projectedReducedModel_monotoneToZero
      (B := B)
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      hsol
  have htranspose_apply :
      Matrix.toEuclideanLin B.transpose = LinearMap.adjoint (Matrix.toEuclideanLin B) := by
    -- The transpose action is the adjoint on the Euclidean carrier.
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := B))
  have htranspose_quadratic :
      inner ℝ dBar (Matrix.toEuclideanLin B.transpose dBar) =
        inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
    -- A real quadratic form agrees with the corresponding transpose pairing on the same vector.
    rw [htranspose_apply]
    simpa [real_inner_comm] using
      (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin B) dBar dBar)
  have hlinear :
      inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar =
        inner ℝ pgrad dBar + skewBar := by
    -- Reuse the established theorem-facing linear normal form for the symmetrized owner.
    simpa [dHat, dBar, pgrad, Bsym, skewBar] using
      projectedSymmetrizedLinear_eq_projectedBarGradient_add_skew
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hquadratic :
      inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) = 2 * quadBar := by
    -- The symmetrized quadratic term is exactly twice the theorem-facing `quadBar`.
    dsimp [Bsym, quadBar]
    calc
      inner ℝ dBar (Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) dBar)
          =
        inner ℝ dBar
          ((1 / 2 : ℝ) •
            (Matrix.toEuclideanLin B dBar + Matrix.toEuclideanLin B.transpose dBar)) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B.transpose dBar) := by
              rw [inner_smul_right, inner_add_right]
              ring
      _ = inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
              rw [htranspose_quadratic]
              ring
      _ = 2 * ((1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)) := by
              ring
      _ = 2 * quadBar := by
              rfl
  have hnormal :
      inner ℝ (g + Matrix.toEuclideanLin Bsym dHat) dBar +
          inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) =
        inner ℝ pgrad dBar + skewBar + 2 * quadBar := by
    -- Combine the linear and quadratic theorem-facing rewrites into the monotone owner form.
    rw [hlinear, hquadratic]
  have hmono' :
      inner ℝ pgrad dBar + skewBar + 2 * quadBar ≤ 0 := by
    -- Rewrite the symmetrized monotone owner once before expanding the local abbreviations.
    rw [← hnormal]
    exact hmono
  -- The stronger reduced-model monotonicity is now available in the theorem-facing variables.
  simpa [dHat, dBar, pgrad, Bsym, skewBar, quadBar] using hmono'

/-- Helper for Chapter13 Lemma 13.6.4: comparing the reduced symmetrized owner with the zero
competitor also gives the same nonpositivity directly in the symmetrized owner normal form. -/
private lemma projectedReducedSymmetrizedOwnerAtZero_nonpos
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    inner ℝ symInput dBar +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤ 0 := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  have hzero :
      inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) ≤ 0 := by
    -- Reuse the exact Step-2 versus zero comparison before symmetrizing the reduced owner.
    simpa [dHat, dBar] using
      projectedDirection_halfShiftedModel_nonpos
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hnormal :
      inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) dBar +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) =
        inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) := by
    -- Rewrite the exact half-shifted owner as the reduced symmetrized quadratic owner.
    simpa [dHat, dBar, Bsym, symInput] using
      (halfShiftedModel_eq_symmetrizedQuadratic
        (B := B)
        (g := g)
        (A := A)
        (d := d)
        (s := dBar))
  -- The zero competitor is now expressed in the same symmetrized owner variables as the
  -- midpoint and Cauchy comparisons.
  rw [hnormal] at hzero
  simpa [dHat, dBar, Bsym, symInput] using hzero

/-- Helper for Chapter13 Lemma 13.6.4: the actual reduced symmetrized gradient differs from the
theorem-facing projected bar gradient by at most one operator-product hat-direction term. -/
private lemma projectedSymmetrizedGradient_normGap
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d : Point) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symGrad := Matrix.toEuclideanLin (P̄[A]) (g + Matrix.toEuclideanLin Bsym dHat)
    let pgrad := P̄ḡ[g, B, A, d]
    ‖symGrad - pgrad‖ ≤ ‖B‖ * ‖dHat‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symGrad := Matrix.toEuclideanLin (P̄[A]) (g + Matrix.toEuclideanLin Bsym dHat)
  let pgrad := P̄ḡ[g, B, A, d]
  have hsym_sub :
      symGrad - pgrad =
        Matrix.toEuclideanLin (P̄[A]) (Matrix.toEuclideanLin (Bsym - B) dHat) := by
    -- Expand both projected gradients and cancel the common `g_k` contribution.
    dsimp [symGrad, pgrad, Bsym, dHat]
    rw [powellYuanProjectedBarGradient_eq, powellYuanBarGradient_eq]
    rw [← LinearMap.map_sub]
    congr 1
    calc
      g + Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) (powellYuanHatDirection (P̄[A]) d) -
          (g + Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))
          =
        Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose))
            (powellYuanHatDirection (P̄[A]) d) -
          Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d) := by
            abel_nf
      _ =
        Matrix.toEuclideanLin
          (((1 / 2 : ℝ) • (B + B.transpose)) - B)
          (powellYuanHatDirection (P̄[A]) d) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hBsym_sub :
      Bsym - B = (1 / 2 : ℝ) • (B.transpose - B) := by
    -- Normalize the symmetrized-Hessian difference to the skew part of `B_k`.
    ext i j
    dsimp [Bsym]
    ring
  have hBsym_sub_norm : ‖Bsym - B‖ ≤ ‖B‖ := by
    -- The skew part is bounded by the same operator norm as the original matrix.
    rw [hBsym_sub]
    calc
      ‖((1 / 2 : ℝ) • (B.transpose - B) : HessianApproximation)‖
          = (1 / 2 : ℝ) * ‖B.transpose - B‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (‖B.transpose‖ + ‖B‖) := by
            gcongr
            exact norm_sub_le _ _
      _ = ‖B‖ := by
            have htranspose_norm : ‖B.transpose‖ = ‖B‖ := by
              simpa using (Matrix.l2_opNorm_conjTranspose (A := B))
            rw [htranspose_norm]
            ring
  have hmulvec :
      ‖Matrix.toEuclideanLin (Bsym - B) dHat‖ ≤ ‖Bsym - B‖ * ‖dHat‖ := by
    -- The operator norm controls the action of the symmetrized-gradient mismatch.
    change ‖WithLp.toLp 2 ((Bsym - B) *ᵥ dHat.ofLp)‖ ≤ ‖Bsym - B‖ * ‖dHat‖
    simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (A := Bsym - B) dHat
  -- First contract through the orthogonal projector, then insert the skew-part norm bound.
  calc
    ‖symGrad - pgrad‖
        = ‖Matrix.toEuclideanLin (P̄[A]) (Matrix.toEuclideanLin (Bsym - B) dHat)‖ := by
            rw [hsym_sub]
    _ ≤ ‖Matrix.toEuclideanLin (Bsym - B) dHat‖ := by
          simpa using
            projectedDirection_norm_le_stepNorm
              (A := A)
              (d := Matrix.toEuclideanLin (Bsym - B) dHat)
    _ ≤ ‖Bsym - B‖ * ‖dHat‖ := hmulvec
    _ ≤ ‖B‖ * ‖dHat‖ := by
          gcongr

/-- Helper for Chapter13 Lemma 13.6.4: the actual reduced symmetrized owner satisfies the
standard Cauchy decrease at its own projected gradient. -/
private lemma projectedReducedSymmetricOwner_cauchyDecrease
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let tSym := min (Δ̄[Δ, A, d]) (‖symGrad‖ / (2 * ‖Bsym‖))
    (3 / 4 : ℝ) * ‖symGrad‖ * tSym ≤
      -(inner ℝ symInput dBar +
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let tSym := min (Δ̄[Δ, A, d]) (‖symGrad‖ / (2 * ‖Bsym‖))
  let α : ℝ := tSym / ‖symGrad‖
  have ht_nonneg : 0 ≤ tSym := by
    -- The reduced symmetrized Cauchy scale is the minimum of two nonnegative quantities.
    refine le_min ?_ ?_
    · rw [powellYuanReducedTrustRegionRadius_eq]
      exact Real.sqrt_nonneg _
    · exact div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  have ht_le_delta : tSym ≤ Δ̄[Δ, A, d] := min_le_left _ _
  have ht_le_curv : tSym ≤ ‖symGrad‖ / (2 * ‖Bsym‖) := min_le_right _ _
  have hs_orth : symGrad ∈ A.toEuclideanLin.rangeᗮ := by
    -- The symmetrized gradient is itself a projected tangential vector.
    dsimp [symGrad, symInput]
    exact projector_apply_mem_rangeOrthogonal (A := A) (u := symInput)
  have hs_norm : ‖(-α : ℝ) • symGrad‖ ≤ Δ̄[Δ, A, d] := by
    -- The explicit Cauchy ray stays inside the reduced ball by construction.
    have hscaled :
        ‖(α : ℝ) • symGrad‖ ≤ tSym := by
      exact scaledVector_norm_le (v := symGrad) ht_nonneg
    have hneg_eq : ‖(-α : ℝ) • symGrad‖ = ‖(α : ℝ) • symGrad‖ := by
      simp
    rw [hneg_eq]
    exact le_trans hscaled ht_le_delta
  have hcompare :=
    projectedReducedSymmetricComparison
      (B := B)
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      (s := (-α : ℝ) • symGrad)
      hsol
      (by simpa using Submodule.smul_mem _ (-α : ℝ) hs_orth)
      hs_norm
  have hpair :
      inner ℝ symInput symGrad = ‖symGrad‖ ^ (2 : ℕ) := by
    -- The projected symmetrized gradient pairs with the full symmetrized gradient input by
    -- squared norm, exactly as for the theorem-facing projected gradient.
    simpa [symGrad] using
      input_inner_projectedDirection_eq_normSq
        (A := A)
        (u := symInput)
  have hquad :
      (tSym ^ (2 : ℕ) * (‖symGrad‖ ^ (2 : ℕ))⁻¹ *
          inner ℝ symGrad (Matrix.toEuclideanLin Bsym symGrad)) * (1 / 2 : ℝ) ≤
        (1 / 4 : ℝ) * ‖symGrad‖ * tSym := by
    -- The same quarter-factor ray estimate applies to the symmetrized Hessian.
    exact projectedBarGradientQuadraticTerm_leQuarter
      (B := Bsym)
      (pgrad := symGrad)
      (t := tSym)
      ht_nonneg
      ht_le_curv
  have htrial :
      inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
        -(tSym * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ)) +
          (tSym ^ (2 : ℕ) * (‖symGrad‖ ^ (2 : ℕ))⁻¹ *
              inner ℝ symGrad (Matrix.toEuclideanLin Bsym symGrad)) * (1 / 2 : ℝ) := by
    -- Evaluate the reduced symmetrized model on the Cauchy ray `-(tSym / ‖symGrad‖) symGrad`.
    have hright :
        inner ℝ symInput ((-α : ℝ) • symGrad) +
            (1 / 2 : ℝ) *
              inner ℝ ((-α : ℝ) • symGrad)
                (Matrix.toEuclideanLin Bsym (((-α : ℝ) • symGrad))) =
          -(tSym * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ)) +
            (tSym ^ (2 : ℕ) * (‖symGrad‖ ^ (2 : ℕ))⁻¹ *
                inner ℝ symGrad (Matrix.toEuclideanLin Bsym symGrad)) * (1 / 2 : ℝ) := by
      -- Expand the linear and quadratic terms on the scaled projected-gradient ray.
      dsimp [α]
      rw [inner_smul_right, LinearMap.map_smul, inner_smul_left, inner_smul_right]
      rw [hpair]
      simp
      ring_nf
    have hcompare' :
        inner ℝ symInput dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
          inner ℝ symInput ((-α : ℝ) • symGrad) +
            (1 / 2 : ℝ) *
              inner ℝ ((-α : ℝ) • symGrad)
                (Matrix.toEuclideanLin Bsym (((-α : ℝ) • symGrad))) := by
      simpa [dHat, dBar, Bsym, symInput, symGrad] using hcompare
    rw [hright] at hcompare'
    exact hcompare'
  have hscale :
      (tSym * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ)) = tSym * ‖symGrad‖ := by
    -- The scalar Cauchy factor collapses to the expected product, including the zero branch.
    by_cases hsymGrad : symGrad = 0
    · simp [hsymGrad]
    · have hsymGrad_norm_ne : ‖symGrad‖ ≠ 0 := by
        exact norm_ne_zero_iff.mpr hsymGrad
      field_simp [pow_two, hsymGrad_norm_ne]
  have htrial' :
      inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
        -(tSym * ‖symGrad‖) + (1 / 4 : ℝ) * ‖symGrad‖ * tSym := by
    -- Replace the quadratic ray term by the quarter-factor bound.
    calc
      inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)
        ≤ -(tSym * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ)) +
            (tSym ^ (2 : ℕ) * (‖symGrad‖ ^ (2 : ℕ))⁻¹ *
                inner ℝ symGrad (Matrix.toEuclideanLin Bsym symGrad)) * (1 / 2 : ℝ) := htrial
      _ ≤ -(tSym * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ)) +
            (1 / 4 : ℝ) * ‖symGrad‖ * tSym := by
              linarith [hquad]
      _ = -(tSym * ‖symGrad‖) + (1 / 4 : ℝ) * ‖symGrad‖ * tSym := by
            calc
              -(tSym * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ)) +
                  (1 / 4 : ℝ) * ‖symGrad‖ * tSym
                  =
                -((tSym * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ))) +
                  (1 / 4 : ℝ) * ‖symGrad‖ * tSym := by
                    ring
              _ = -(tSym * ‖symGrad‖) + (1 / 4 : ℝ) * ‖symGrad‖ * tSym := by
                    rw [hscale]
  -- Rearranging the symmetrized reduced-model comparison yields the owner-side three-quarter
  -- Cauchy decrease.
  linarith [htrial']

/-- Helper for Chapter13 Lemma 13.6.4: pairing the symmetrized input with the projected Step-2
direction only sees the projected component of the input. -/
private lemma symmetrizedInput_inner_projectedDirection_eq
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d : Point) :
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let dHat := powellYuanHatDirection (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    inner ℝ symInput dBar = inner ℝ symGrad dBar := by
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let dHat := powellYuanHatDirection (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  have hdBar_orth :
      dBar ∈ A.toEuclideanLin.rangeᗮ := by
    -- The projected Step-2 direction lies in the tangential orthogonal complement.
    simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
  let proj : Point :=
    ((A.toEuclideanLin.range.orthogonalProjectionOnto symInput : A.toEuclideanLin.range) : Point)
  have hsymGrad_eq :
      symGrad = symInput - proj := by
    -- Expand the symmetrized projected gradient as the orthogonal-complement component.
    dsimp [symGrad, proj]
    simpa using projectedDirection_eq_sub_rangeProjection (A := A) (d := symInput)
  have hdecomp : symInput = symGrad + proj := by
    exact sub_eq_iff_eq_add.mp hsymGrad_eq.symm
  have hproj_orth : inner ℝ proj dBar = 0 := by
    have horth :
        inner ℝ dBar proj = 0 := by
      exact (Submodule.mem_orthogonal' _ _).1 hdBar_orth _
        (A.toEuclideanLin.range.orthogonalProjectionOnto symInput).2
    simpa [real_inner_comm] using horth
  -- Remove the range component of `symInput` against the projected Step-2 direction.
  calc
    inner ℝ symInput dBar = inner ℝ (symGrad + proj) dBar := by rw [hdecomp]
    _ = inner ℝ symGrad dBar + inner ℝ proj dBar := by rw [inner_add_left]
    _ = inner ℝ symGrad dBar := by rw [hproj_orth, add_zero]

/-- Helper for Chapter13 Lemma 13.6.4: the theorem-facing quarter-factor can be transported to
the symmetrized-owner half-factor at the cost of one projected gradient-gap term. -/
private lemma symmetrizedInput_inner_projectedBarGradient_eq
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (_hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    inner ℝ symInput pgrad = inner ℝ symGrad pgrad := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  have hpgrad_orth :
      pgrad ∈ A.toEuclideanLin.rangeᗮ := by
    -- The theorem-facing projected bar gradient is tangential by construction.
    simpa [pgrad] using
      projectedBarGradient_mem_rangeOrthogonal
        (g := g)
        (B := B)
        (A := A)
        (d := d)
  let proj : Point :=
    ((A.toEuclideanLin.range.orthogonalProjectionOnto symInput : A.toEuclideanLin.range) : Point)
  have hsymGrad_eq :
      symGrad = symInput - proj := by
    -- Rewrite the projected symmetrized input as the orthogonal-complement component of
    -- `symInput`.
    dsimp [symGrad, proj]
    simpa using projectedDirection_eq_sub_rangeProjection (A := A) (d := symInput)
  have hdecomp : symInput = symGrad + proj := by
    -- Reassemble the full symmetrized input from its projected and range pieces.
    exact sub_eq_iff_eq_add.mp hsymGrad_eq.symm
  have hproj_orth : inner ℝ proj pgrad = 0 := by
    -- The range projection of `symInput` is orthogonal to the theorem-facing projected gradient.
    have horth :
        inner ℝ pgrad proj = 0 := by
      exact (Submodule.mem_orthogonal' _ _).1 hpgrad_orth _
        (A.toEuclideanLin.range.orthogonalProjectionOnto symInput).2
    simpa [real_inner_comm] using horth
  -- Expanding along the orthogonal decomposition deletes the range component against `pgrad`.
  calc
    inner ℝ symInput pgrad = inner ℝ (symGrad + proj) pgrad := by rw [hdecomp]
    _ = inner ℝ symGrad pgrad + inner ℝ proj pgrad := by rw [inner_add_left]
    _ = inner ℝ symGrad pgrad := by rw [hproj_orth, add_zero]

/-- Helper for Chapter13 Lemma 13.6.4: pairing the symmetrized owner gradient with the
theorem-facing projected bar gradient is bounded below by the norm square up to one explicit
gap term. -/
private lemma symmetrizedProjectedBarGradientPairing_ge_sq_sub_gap
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d : Point) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    ‖pgrad‖ ^ (2 : ℕ) - ‖symGrad - pgrad‖ * ‖pgrad‖ ≤ inner ℝ symGrad pgrad := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  have hdecomp : pgrad + (symGrad - pgrad) = symGrad := by
    -- Split the symmetrized gradient into the theorem-facing projected gradient plus the gap.
    abel_nf
  have hgap_lower :
      -(‖symGrad - pgrad‖ * ‖pgrad‖) ≤ inner ℝ (symGrad - pgrad) pgrad := by
    -- Cauchy-Schwarz controls the perturbative gap pairing.
    have hgap_abs :
        |inner ℝ (symGrad - pgrad) pgrad| ≤ ‖symGrad - pgrad‖ * ‖pgrad‖ := by
      simpa [mul_comm] using abs_real_inner_le_norm (symGrad - pgrad) pgrad
    exact (abs_le.mp hgap_abs).1
  -- Expanding `symGrad = pgrad + (symGrad - pgrad)` isolates the main norm-square term.
  calc
    ‖pgrad‖ ^ (2 : ℕ) - ‖symGrad - pgrad‖ * ‖pgrad‖
      = inner ℝ pgrad pgrad - ‖symGrad - pgrad‖ * ‖pgrad‖ := by
          rw [real_inner_self_eq_norm_sq]
    _ ≤ inner ℝ pgrad pgrad + inner ℝ (symGrad - pgrad) pgrad := by
          linarith
    _ = inner ℝ (pgrad + (symGrad - pgrad)) pgrad := by
          rw [inner_add_left]
    _ = inner ℝ symGrad pgrad := by
          rw [hdecomp]

/-- Helper for Chapter13 Lemma 13.6.4: on the symmetrized radius branch, the reduced trust-region
radius is controlled by the norm of the projected Step-2 direction. -/
private lemma projectedSymmetrizedRadiusScale_le_two_mul_projectedDirectionNorm
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym (powellYuanHatDirection (P̄[A]) d)
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      Δ̄[Δ, A, d] ≤ 2 * ‖dBar‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  dsimp [dBar, Bsym, symInput, symGrad]
  intro hRadiusSym
  have hdBar_le_delta : ‖dBar‖ ≤ Δ̄[Δ, A, d] := by
    -- Feasibility of the Step-2 solution keeps the projected direction inside the reduced ball.
    simpa [dBar] using
      projectedDirection_norm_le_reducedRadius
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hBsym_scale :
      ‖Bsym‖ * Δ̄[Δ, A, d] ≤ (1 / 2 : ℝ) * ‖symGrad‖ := by
    -- Repackage the radius-branch hypothesis without a division so it can feed `nlinarith`.
    by_cases hBsym : ‖Bsym‖ = 0
    · simp [hBsym]
    · have hden_pos : 0 < 2 * ‖Bsym‖ := by
        positivity
      have hmul := (le_div_iff₀ hden_pos).mp hRadiusSym
      linarith
  have hcauchy :
      (3 / 4 : ℝ) * ‖symGrad‖ * Δ̄[Δ, A, d] ≤
        -(inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
    -- Freeze the reduced symmetrized Cauchy decrease at the radius branch `tSym = Δ̄`.
    have htSym_eq :
        min (Δ̄[Δ, A, d]) (‖symGrad‖ / (2 * ‖Bsym‖)) = Δ̄[Δ, A, d] :=
      min_eq_left hRadiusSym
    have hcauchy' :=
      projectedReducedSymmetricOwner_cauchyDecrease
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
    dsimp [dHat, dBar, Bsym, symInput, symGrad] at hcauchy' ⊢
    rw [htSym_eq] at hcauchy'
    exact hcauchy'
  have hquad_abs :
      |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| ≤
        (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by
    -- The symmetrized quadratic remainder is at most quarter-scale on the radius branch.
    have hinner_abs :
        |inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| ≤
          ‖dBar‖ * ‖Matrix.toEuclideanLin Bsym dBar‖ := by
      simpa [mul_comm] using
        abs_real_inner_le_norm dBar (Matrix.toEuclideanLin Bsym dBar)
    have hmulvec :
        ‖Matrix.toEuclideanLin Bsym dBar‖ ≤ ‖Bsym‖ * ‖dBar‖ := by
      simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (A := Bsym) dBar
    have hquad_prod :
        |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| ≤
          (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
      calc
        |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)|
            = (1 / 2 : ℝ) * |inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| := by
                rw [abs_mul, abs_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖dBar‖ * ‖Matrix.toEuclideanLin Bsym dBar‖) := by
              gcongr
        _ ≤ (1 / 2 : ℝ) * (‖dBar‖ * (‖Bsym‖ * ‖dBar‖)) := by
              gcongr
        _ = (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
              ring
    have hquad_scale :
        (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) ≤
          (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by
      have hdelta_scale :
          ‖Bsym‖ * ‖dBar‖ ≤ (1 / 2 : ℝ) * ‖symGrad‖ := by
        calc
          ‖Bsym‖ * ‖dBar‖ ≤ ‖Bsym‖ * Δ̄[Δ, A, d] := by
            gcongr
          _ ≤ (1 / 2 : ℝ) * ‖symGrad‖ := hBsym_scale
      calc
        (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ))
            = ((1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖)) * ‖dBar‖ := by ring
        _ ≤ ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖symGrad‖)) * ‖dBar‖ := by
              gcongr
        _ = (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by ring
    exact le_trans hquad_prod hquad_scale
  have hquad_upper :
      -(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
        (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by
    have hneg_quad :
        -(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
          |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| := by
      calc
        -(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)
            = -((1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
                ring
        _ ≤ |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| := by
              exact neg_le_abs _
    exact le_trans hneg_quad hquad_abs
  have hlinear :
      (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ ≤ -inner ℝ symInput dBar := by
    -- The radius-branch Cauchy decrease dominates the symmetrized linear term after the
    -- quadratic remainder is absorbed by the quarter-scale estimate above.
    have hcauchy' :
        (3 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ ≤
          -(inner ℝ symInput dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
      calc
        (3 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖
            ≤ (3 / 4 : ℝ) * ‖symGrad‖ * Δ̄[Δ, A, d] := by
                gcongr
        _ ≤
            -(inner ℝ symInput dBar +
              (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := hcauchy
    linarith
  by_cases hsymGrad : symGrad = 0
  · -- A zero symmetrized gradient collapses the reduced radius on the radius branch.
    have hdelta_nonneg : 0 ≤ Δ̄[Δ, A, d] := by
      rw [powellYuanReducedTrustRegionRadius_eq]
      exact Real.sqrt_nonneg _
    have hdelta_zero : Δ̄[Δ, A, d] = 0 := by
      have hsymGrad_norm_zero :
          ‖(Matrix.toEuclideanLin (P̄[A]))
              (g + Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose))
                (powellYuanHatDirection (P̄[A]) d))‖ = 0 := by
        simpa [dHat, Bsym, symInput, symGrad] using congrArg norm hsymGrad
      have hupper : Δ̄[Δ, A, d] ≤ 0 := by
        rw [hsymGrad_norm_zero] at hRadiusSym
        simpa using hRadiusSym
      exact le_antisymm hupper hdelta_nonneg
    simp [hdelta_zero]
  · -- Divide the linear estimate by the positive symmetrized gradient norm.
    have hsymGrad_pos : 0 < ‖symGrad‖ := norm_pos_iff.mpr hsymGrad
    have hsymInput_linear :
        inner ℝ symInput dBar = inner ℝ symGrad dBar := by
      simpa [dBar, dHat, Bsym, symInput, symGrad] using
        symmetrizedInput_inner_projectedDirection_eq
          (B := B)
          (g := g)
          (A := A)
          (d := d)
    have hcs :
        -inner ℝ symInput dBar ≤ ‖symGrad‖ * ‖dBar‖ := by
      rw [hsymInput_linear]
      calc
        -inner ℝ symGrad dBar ≤ |inner ℝ symGrad dBar| := by
          exact neg_le_abs _
        _ ≤ ‖symGrad‖ * ‖dBar‖ := by
          simpa [mul_comm] using
            abs_real_inner_le_norm symGrad dBar
    have hdelta_bound :
        (3 / 4 : ℝ) * ‖symGrad‖ * Δ̄[Δ, A, d] ≤
          (5 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by
      linarith
    nlinarith [hdelta_bound, hsymGrad_pos]

/-- Helper for Chapter13 Lemma 13.6.4: on the symmetrized radius branch, the symmetrized linear
term already gives half of the theorem-facing Cauchy factor against the projected Step-2
direction. -/
private lemma projectedSymmetrizedRadiusHalfLinearDecrease
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym (powellYuanHatDirection (P̄[A]) d)
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ ≤ -inner ℝ symInput dBar := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  dsimp [dBar, Bsym, symInput, symGrad]
  intro hRadiusSym
  have hdBar_le_delta : ‖dBar‖ ≤ Δ̄[Δ, A, d] := by
    -- The projected Step-2 direction stays inside the reduced trust-region radius.
    simpa [dBar] using
      projectedDirection_norm_le_reducedRadius
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hBsym_scale :
      ‖Bsym‖ * Δ̄[Δ, A, d] ≤ (1 / 2 : ℝ) * ‖symGrad‖ := by
    -- Rewrite the radius-branch cutoff without divisions.
    by_cases hBsym : ‖Bsym‖ = 0
    · simp [hBsym]
    · have hden_pos : 0 < 2 * ‖Bsym‖ := by
        positivity
      have hmul := (le_div_iff₀ hden_pos).mp hRadiusSym
      linarith
  have hcauchy :
      (3 / 4 : ℝ) * ‖symGrad‖ * Δ̄[Δ, A, d] ≤
        -(inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
    -- Spend the owner-side Cauchy decrease at the radius branch `tSym = Δ̄`.
    have htSym_eq :
        min (Δ̄[Δ, A, d]) (‖symGrad‖ / (2 * ‖Bsym‖)) = Δ̄[Δ, A, d] :=
      min_eq_left hRadiusSym
    have hcauchy' :=
      projectedReducedSymmetricOwner_cauchyDecrease
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
    dsimp [dHat, dBar, Bsym, symInput, symGrad] at hcauchy' ⊢
    rw [htSym_eq] at hcauchy'
    exact hcauchy'
  have hquad_abs :
      |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| ≤
        (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by
    -- The symmetrized quadratic remainder is quarter-scale on the radius branch.
    have hinner_abs :
        |inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| ≤
          ‖dBar‖ * ‖Matrix.toEuclideanLin Bsym dBar‖ := by
      simpa [mul_comm] using
        abs_real_inner_le_norm dBar (Matrix.toEuclideanLin Bsym dBar)
    have hmulvec :
        ‖Matrix.toEuclideanLin Bsym dBar‖ ≤ ‖Bsym‖ * ‖dBar‖ := by
      simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (A := Bsym) dBar
    have hquad_prod :
        |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| ≤
          (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
      calc
        |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)|
            = (1 / 2 : ℝ) * |inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| := by
                rw [abs_mul, abs_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖dBar‖ * ‖Matrix.toEuclideanLin Bsym dBar‖) := by
              gcongr
        _ ≤ (1 / 2 : ℝ) * (‖dBar‖ * (‖Bsym‖ * ‖dBar‖)) := by
              gcongr
        _ = (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
              ring
    have hquad_scale :
        (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) ≤
          (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by
      have hdelta_scale :
          ‖Bsym‖ * ‖dBar‖ ≤ (1 / 2 : ℝ) * ‖symGrad‖ := by
        calc
          ‖Bsym‖ * ‖dBar‖ ≤ ‖Bsym‖ * Δ̄[Δ, A, d] := by
            gcongr
          _ ≤ (1 / 2 : ℝ) * ‖symGrad‖ := hBsym_scale
      calc
        (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ))
            = ((1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖)) * ‖dBar‖ := by ring
        _ ≤ ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖symGrad‖)) * ‖dBar‖ := by
              gcongr
        _ = (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by ring
    exact le_trans hquad_prod hquad_scale
  have hcauchy' :
      (3 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ ≤
        -(inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
    calc
      (3 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖
          ≤ (3 / 4 : ℝ) * ‖symGrad‖ * Δ̄[Δ, A, d] := by
              gcongr
      _ ≤
          -(inner ℝ symInput dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := hcauchy
  have hquad_upper :
      -(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
        (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by
    have hneg_quad :
        -(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
          |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| := by
      calc
        -(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)
            = -((1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
                ring
        _ ≤ |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| := by
              exact neg_le_abs _
    exact le_trans hneg_quad hquad_abs
  -- Absorb the symmetrized quadratic remainder into the quarter-scale estimate and keep the
  -- linear owner term on the right.
  linarith

/-- Helper for Chapter13 Lemma 13.6.4: if the symmetrized Hessian vanishes and the projected
symmetrized gradient is nonzero, the linear reduced model still attains the full-radius Cauchy
decrease on the tangential subspace. -/
private lemma zeroSymmetrizedFullRadiusLinearComparison
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    ‖Bsym‖ = 0 →
      symGrad ≠ 0 →
      Δ̄[Δ, A, d] * ‖symGrad‖ ≤ -inner ℝ symInput dBar := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  dsimp [dHat, dBar, Bsym, symInput, symGrad]
  intro hBsym0 hsymGrad
  have hBsym_eq : Bsym = 0 := norm_eq_zero.mp hBsym0
  have hsymGrad_orth :
      symGrad ∈ A.toEuclideanLin.rangeᗮ := by
    -- The projected symmetrized gradient is tangential, so its scaled Cauchy ray is too.
    dsimp [symGrad, symInput]
    exact projector_apply_mem_rangeOrthogonal (A := A) (u := symInput)
  let α : ℝ := Δ̄[Δ, A, d] / ‖symGrad‖
  let s : Point := (-α : ℝ) • symGrad
  have hdelta_nonneg : 0 ≤ Δ̄[Δ, A, d] := by
    -- The reduced radius is a square root and is therefore nonnegative.
    rw [powellYuanReducedTrustRegionRadius_eq]
    exact Real.sqrt_nonneg _
  have hs_norm : ‖s‖ ≤ Δ̄[Δ, A, d] := by
    -- The explicit full-radius Cauchy ray stays inside the reduced ball.
    have hscaled :
        ‖(α : ℝ) • symGrad‖ ≤ Δ̄[Δ, A, d] := by
      exact scaledVector_norm_le (v := symGrad) hdelta_nonneg
    have hneg_eq : ‖s‖ = ‖(α : ℝ) • symGrad‖ := by
      simp [s]
    rw [hneg_eq]
    exact hscaled
  have hcompare :=
    projectedReducedSymmetricComparison
      (B := B)
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      (s := s)
      hsol
      (by simpa [s] using Submodule.smul_mem _ (-α : ℝ) hsymGrad_orth)
      hs_norm
  have hpair :
      inner ℝ symInput symGrad = ‖symGrad‖ ^ (2 : ℕ) := by
    -- The projected symmetrized gradient pairs with the full symmetrized input by squared norm.
    simpa [symGrad] using
      input_inner_projectedDirection_eq_normSq
        (A := A)
        (u := symInput)
  have hray :
      inner ℝ symInput s = -(Δ̄[Δ, A, d] * ‖symGrad‖) := by
    -- Evaluating the linear model on the full-radius ray collapses to radius times gradient.
    have hscale :
        (Δ̄[Δ, A, d] * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ)) =
          Δ̄[Δ, A, d] * ‖symGrad‖ := by
      have hsymGrad_norm_ne : ‖symGrad‖ ≠ 0 := by
        exact norm_ne_zero_iff.mpr hsymGrad
      field_simp [pow_two, hsymGrad_norm_ne]
    calc
      inner ℝ symInput s = (-α : ℝ) * inner ℝ symInput symGrad := by
        rw [show s = (-α : ℝ) • symGrad by rfl, inner_smul_right]
      _ = -(Δ̄[Δ, A, d] * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ)) := by
            rw [hpair]
            dsimp [α]
            ring
      _ = -(Δ̄[Δ, A, d] * ‖symGrad‖) := by
            calc
              -(Δ̄[Δ, A, d] * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ))
                  = -((Δ̄[Δ, A, d] * ‖symGrad‖⁻¹) * (‖symGrad‖ ^ (2 : ℕ))) := by
                      ring
              _ = -(Δ̄[Δ, A, d] * ‖symGrad‖) := by
                    rw [hscale]
  have hcompareLinear : inner ℝ symInput dBar ≤ inner ℝ symInput s := by
    -- Zero symmetrized curvature deletes both quadratic terms from the reduced comparison.
    have hquad_left_zero :
        (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) = 0 := by
      simp [hBsym_eq]
    have hquad_right_zero :
        (1 / 2 : ℝ) * inner ℝ s (Matrix.toEuclideanLin Bsym s) = 0 := by
      simp [hBsym_eq]
    linarith [hcompare, hquad_left_zero, hquad_right_zero]
  have hmodel :
      inner ℝ symInput dBar ≤ -(Δ̄[Δ, A, d] * ‖symGrad‖) := by
    -- The projected Step-2 direction is at least as good as the full-radius Cauchy ray.
    exact le_trans hcompareLinear (le_of_eq hray)
  linarith [hmodel]

/-- Helper for Chapter13 Lemma 13.6.4: if the symmetrized Hessian vanishes and the projected
symmetrized gradient is nonzero, the reduced trust-region radius is already controlled by the
projected Step-2 direction. -/
private lemma zeroSymmetrizedCurvature_reducedRadius_le_projectedDirectionNorm
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    ‖Bsym‖ = 0 →
      symGrad ≠ 0 →
      Δ̄[Δ, A, d] ≤ ‖dBar‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  dsimp [dHat, dBar, Bsym, symInput, symGrad]
  intro hBsym0 hsymGrad
  have hmodel :
      Δ̄[Δ, A, d] * ‖symGrad‖ ≤ -inner ℝ symInput dBar := by
    -- Route correction: reuse the explicit full-radius Cauchy comparison instead of reopening
    -- the entire zero-curvature ray construction inside this scalar endgame.
    simpa [dHat, dBar, Bsym, symInput, symGrad] using
      zeroSymmetrizedFullRadiusLinearComparison
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        hBsym0
        hsymGrad
  have hprojected :
      inner ℝ symInput dBar = inner ℝ symGrad dBar := by
    -- The projected Step-2 direction only sees the tangential component of the symmetrized
    -- input.
    simpa [dBar, dHat, Bsym, symInput, symGrad] using
      symmetrizedInput_inner_projectedDirection_eq
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hcs :
      -inner ℝ symInput dBar ≤ ‖symGrad‖ * ‖dBar‖ := by
    -- Cauchy-Schwarz converts the linear decrease into a bound on the projected-direction norm.
    rw [hprojected]
    calc
      -inner ℝ symGrad dBar ≤ |inner ℝ symGrad dBar| := by
        exact neg_le_abs _
      _ ≤ ‖symGrad‖ * ‖dBar‖ := by
        simpa [mul_comm] using abs_real_inner_le_norm symGrad dBar
  have hsymGrad_pos : 0 < ‖symGrad‖ := norm_pos_iff.mpr hsymGrad
  have hbound : Δ̄[Δ, A, d] * ‖symGrad‖ ≤ ‖symGrad‖ * ‖dBar‖ := by
    exact le_trans hmodel hcs
  nlinarith [hbound, hsymGrad_pos]

/-- Helper for Chapter13 Lemma 13.6.4: when the symmetrized Hessian vanishes, the reduced model
is linear along the tangential subspace, so the projected Step-2 direction realizes the full
radius-times-gradient decrease on that subspace. -/
private lemma zeroSymmetrizedLinearDecreaseAtProjectedDirection
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    ‖Bsym‖ = 0 →
      symGrad ≠ 0 →
      ‖symGrad‖ * ‖dBar‖ ≤ -inner ℝ symInput dBar := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  dsimp [dHat, dBar, Bsym, symInput, symGrad]
  intro hBsym0 hsymGrad
  have hdBar_le_delta :
      ‖dBar‖ ≤ Δ̄[Δ, A, d] := by
    -- Feasibility of the Step-2 solution keeps the projected direction inside the reduced ball.
    simpa [dBar] using
      projectedDirection_norm_le_reducedRadius
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hfullRadius :
      Δ̄[Δ, A, d] * ‖symGrad‖ ≤ -inner ℝ symInput dBar := by
    -- Route correction: consume the standalone full-radius Cauchy comparison instead of
    -- rebuilding the explicit ray inside the theorem-facing endgame.
    simpa [dHat, dBar, Bsym, symInput, symGrad] using
      zeroSymmetrizedFullRadiusLinearComparison
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        hBsym0
        hsymGrad
  have hsymGrad_nonneg : 0 ≤ ‖symGrad‖ := norm_nonneg _
  calc
    ‖symGrad‖ * ‖dBar‖ ≤ ‖symGrad‖ * Δ̄[Δ, A, d] := by
      gcongr
    _ = Δ̄[Δ, A, d] * ‖symGrad‖ := by ring
    _ ≤ -inner ℝ symInput dBar := hfullRadius

/-- Helper for Chapter13 Lemma 13.6.4: transporting the symmetrized projected gradient back to
the theorem-facing projected bar gradient costs one operator-product remainder in the pairing with
the projected Step-2 direction. -/
private lemma symmetrizedGradientGapInnerAbs_le_operatorRemainder
    (B : HessianApproximation) (g : Point) (A : Jacobian) (d : Point) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    |inner ℝ (symGrad - pgrad) dBar| ≤ ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  have hgap :
      ‖symGrad - pgrad‖ ≤ ‖B‖ * ‖dHat‖ := by
    -- The symmetrized/theorem-facing gradient gap is still one operator-product term.
    simpa [dHat, Bsym, symInput, symGrad, pgrad] using
      projectedSymmetrizedGradient_normGap
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  -- Cauchy-Schwarz turns the norm gap into the pairing remainder needed by the transport step.
  calc
    |inner ℝ (symGrad - pgrad) dBar| ≤ ‖symGrad - pgrad‖ * ‖dBar‖ := by
      simpa [mul_comm] using abs_real_inner_le_norm (symGrad - pgrad) dBar
    _ ≤ (‖B‖ * ‖dHat‖) * ‖dBar‖ := by
      gcongr
    _ = ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
      ring

/-- Helper for Chapter13 Lemma 13.6.4: transporting the symmetrized linear owner term back to the
theorem-facing projected bar gradient costs one operator-product hat-direction term. -/
private lemma projectedSymmetrizedLinearTransport
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (_hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    (-inner ℝ symInput dBar) ≤
      -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  dsimp [dHat, dBar, Bsym, symInput, symGrad, pgrad]
  have hprojected :
      inner ℝ symInput dBar = inner ℝ symGrad dBar := by
    -- First delete the range component of `symInput` against the tangential Step-2 direction.
    simpa [dHat, dBar, Bsym, symInput, symGrad] using
      symmetrizedInput_inner_projectedDirection_eq
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hgap_abs :
      |inner ℝ (symGrad - pgrad) dBar| ≤ ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- Then package the theorem-facing transport cost as one operator-product pairing remainder.
    simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad] using
      symmetrizedGradientGapInnerAbs_le_operatorRemainder
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hsplit :
      inner ℝ symGrad dBar =
        inner ℝ pgrad dBar + inner ℝ (symGrad - pgrad) dBar := by
    -- Split the symmetrized owner gradient into the theorem-facing gradient plus the gap term.
    calc
      inner ℝ symGrad dBar = inner ℝ (pgrad + (symGrad - pgrad)) dBar := by
        congr 1
        abel_nf
      _ = inner ℝ pgrad dBar + inner ℝ (symGrad - pgrad) dBar := by
        rw [inner_add_left]
  have hgap_linear :
      -inner ℝ (symGrad - pgrad) dBar ≤ ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- The pairing remainder is controlled by its absolute value.
    exact le_trans (neg_le_abs _) hgap_abs
  rw [hprojected, hsplit]
  linarith

/-- Helper for Chapter13 Lemma 13.6.4: the degenerate branch `‖Bsym‖ = 0` is handled by the
radius identity forced by the linear reduced model, then transported back to the theorem-facing
projected bar gradient. -/
private lemma projectedBarGradientZeroSymCurvatureNonradiusSymGradZeroCore
    (B : HessianApproximation)
    (dHat dBar symInput symGrad pgrad d : Point)
    (t : ℝ)
    (hgap : ‖symGrad - pgrad‖ ≤ ‖B‖ * ‖dHat‖)
    (hsymInput_linear : inner ℝ symInput dBar = inner ℝ symGrad dBar)
    (htransport :
      -inner ℝ symInput dBar ≤
        -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖)
    (hdBar_le_step : ‖dBar‖ ≤ ‖d‖)
    (hdHat_le_step : ‖dHat‖ ≤ ‖d‖)
    (ht_nonneg : 0 ≤ t)
    (ht_le_curvature : t ≤ ‖pgrad‖ / (2 * ‖B‖))
    (hsymGrad : symGrad = 0) :
    (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
      -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
  have hsymGap : ‖pgrad‖ ≤ ‖B‖ * ‖dHat‖ := by
    -- When the symmetrized projected gradient vanishes, only the transport gap remains.
    simpa [hsymGrad] using hgap
  by_cases hB : ‖B‖ = 0
  · have ht_nonpos : t ≤ 0 := by
      simpa [hB] using ht_le_curvature
    have ht_zero : t = 0 := le_antisymm ht_nonpos ht_nonneg
    have hpgrad_norm_zero : ‖pgrad‖ = 0 := by
      have hpgrad_norm_nonpos : ‖pgrad‖ ≤ 0 := by
        simpa [hB] using hsymGap
      exact le_antisymm hpgrad_norm_nonpos (norm_nonneg _)
    have hpgrad_zero : pgrad = 0 := norm_eq_zero.mp hpgrad_norm_zero
    simp [hB, ht_zero, hpgrad_zero]
  · have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hB)
    have hmain :
        (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
          (1 / 8 : ℝ) * ‖B‖ * ‖dHat‖ * ‖d‖ := by
      -- Spend the theorem-facing curvature cap and the vanishing-symmetrized-gradient gap once.
      calc
        (1 / 4 : ℝ) * ‖pgrad‖ * t
            ≤ (1 / 4 : ℝ) * ‖pgrad‖ * (‖pgrad‖ / (2 * ‖B‖)) := by
                gcongr
        _ = ‖pgrad‖ ^ (2 : ℕ) / (8 * ‖B‖) := by
              field_simp [pow_two, hB_pos.ne']
              ring
        _ ≤ (‖B‖ * ‖dHat‖) ^ (2 : ℕ) / (8 * ‖B‖) := by
              have hgap_sq :
                  ‖pgrad‖ ^ (2 : ℕ) ≤ (‖B‖ * ‖dHat‖) ^ (2 : ℕ) := by
                nlinarith [hsymGap, norm_nonneg pgrad, norm_nonneg B, norm_nonneg dHat]
              gcongr
        _ = (1 / 8 : ℝ) * ‖B‖ * ‖dHat‖ ^ (2 : ℕ) := by
              rw [pow_two]
              field_simp [hB_pos.ne']
        _ = (1 / 8 : ℝ) * ‖B‖ * (‖dHat‖ * ‖dHat‖) := by ring
        _ ≤ (1 / 8 : ℝ) * ‖B‖ * (‖dHat‖ * ‖d‖) := by
              gcongr
        _ = (1 / 8 : ℝ) * ‖B‖ * ‖dHat‖ * ‖d‖ := by ring
    have htransport_zero :
        0 ≤ -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
      -- The transported zero symmetrized linear term collapses to zero.
      have htransport' := htransport
      rw [hsymInput_linear, hsymGrad] at htransport'
      simpa using htransport'
    have hrhs :
        ‖B‖ * ‖dHat‖ * ‖d‖ ≤
          -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
      have hbdBar_le :
          ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by
        gcongr
      linarith
    have hmain' :
        (1 / 8 : ℝ) * ‖B‖ * ‖dHat‖ * ‖d‖ ≤
          -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
      have hnonneg : 0 ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by positivity
      linarith
    exact le_trans hmain hmain'

/-- Helper for Chapter13 Lemma 13.6.4: when the zero-curvature branch has nonvanishing
symmetrized projected gradient, the reduced linear decrease and the single transport gap already
produce the theorem-facing quarter decrease. -/
private lemma projectedBarGradientZeroSymCurvatureNonradiusSymGradNonzeroCore
    (B : HessianApproximation)
    (dHat dBar symInput symGrad pgrad d : Point)
    (t : ℝ)
    (hgap : ‖symGrad - pgrad‖ ≤ ‖B‖ * ‖dHat‖)
    (htransport :
      -inner ℝ symInput dBar ≤
        -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖)
    (hdBar_le_step : ‖dBar‖ ≤ ‖d‖)
    (ht_le_dBar : t ≤ ‖dBar‖)
    (hlinear : ‖symGrad‖ * ‖dBar‖ ≤ -inner ℝ symInput dBar) :
    (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
      -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
  have hfactor :
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ +
          (1 / 4 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- First replace the theorem-facing Cauchy scale by `‖d̄_k‖`, then spend the
    -- symmetrized-gradient gap once.
    have hpgrad_le :
        ‖pgrad‖ ≤ ‖symGrad‖ + ‖symGrad - pgrad‖ := by
      calc
        ‖pgrad‖ = ‖symGrad - (symGrad - pgrad)‖ := by
          congr 1
          abel_nf
        _ ≤ ‖symGrad‖ + ‖symGrad - pgrad‖ := norm_sub_le _ _
    calc
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤ (1 / 4 : ℝ) * ‖pgrad‖ * ‖dBar‖ := by
        gcongr
      _ ≤ (1 / 4 : ℝ) * (‖symGrad‖ + ‖symGrad - pgrad‖) * ‖dBar‖ := by
        gcongr
      _ = (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ +
            (1 / 4 : ℝ) * ‖symGrad - pgrad‖ * ‖dBar‖ := by
              ring
      _ ≤ (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ +
            (1 / 4 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
              have hgap' :
                  (1 / 4 : ℝ) * ‖symGrad - pgrad‖ * ‖dBar‖ ≤
                    (1 / 4 : ℝ) * (‖B‖ * ‖dHat‖) * ‖dBar‖ := by
                gcongr
              simpa [mul_assoc] using add_le_add_left hgap'
  have hquarter_linear :
      (1 / 4 : ℝ) * ‖symGrad‖ * ‖dBar‖ ≤ -inner ℝ symInput dBar := by
    -- The full zero-curvature linear decrease is stronger than the quarter factor we need.
    have hnonneg : 0 ≤ ‖symGrad‖ * ‖dBar‖ := by positivity
    linarith
  have hcore :
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + (5 / 4 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- Combine the zero-curvature linear decrease with the transport remainder.
    linarith
  have hfinal :
      -inner ℝ pgrad dBar + (5 / 4 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
    -- Spend the final contraction `‖d̄_k‖ ≤ ‖d_k‖` only once, at the theorem-facing tail.
    have hstep :
        (5 / 4 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤
          (5 / 4 : ℝ) * ‖B‖ * ‖dHat‖ * ‖d‖ := by
      gcongr
    have hcoeff :
        (5 / 4 : ℝ) * ‖B‖ * ‖dHat‖ * ‖d‖ ≤
          2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
      have hprod_nonneg : 0 ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by positivity
      linarith
    linarith
  exact le_trans hcore hfinal

/-- Helper for Chapter13 Lemma 13.6.4: the degenerate branch `‖Bsym‖ = 0` is handled by the
radius identity forced by the linear reduced model, then transported back to the theorem-facing
projected bar gradient. -/
private lemma projectedBarGradientZeroSymCurvatureNonradius
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    ‖Bsym‖ = 0 →
      ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  change
    ‖Bsym‖ = 0 →
      ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖
  intro hBsym0 _hNonradius
  have hdBar_le_step : ‖dBar‖ ≤ ‖d‖ := by
    -- The final operator-product contraction is deferred to the last line of the branch.
    simpa [dBar] using
      projectedDirection_norm_le_stepNorm
        (A := A)
        (d := d)
  have hdHat_le_step : ‖dHat‖ ≤ ‖d‖ := by
    simpa [dHat] using hatDirection_norm_le_stepNorm (A := A) (d := d)
  have hgap :
      ‖symGrad - pgrad‖ ≤ ‖B‖ * ‖dHat‖ := by
    -- The theorem-facing and symmetrized projected gradients still differ by a single
    -- hat-direction operator-product term.
    simpa [dHat, Bsym, symInput, symGrad, pgrad] using
      projectedSymmetrizedGradient_normGap
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have htransport :
      -inner ℝ symInput dBar ≤
        -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- Move the zero-curvature linear decrease back to the theorem-facing projected gradient.
    simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad] using
      projectedSymmetrizedLinearTransport
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hsymInput_linear :
      inner ℝ symInput dBar = inner ℝ symGrad dBar := by
    simpa [dHat, dBar, Bsym, symInput, symGrad] using
      symmetrizedInput_inner_projectedDirection_eq
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  by_cases hsymGrad : symGrad = 0
  · have ht_nonneg : 0 ≤ t := by
      -- The theorem-facing Cauchy scale is still the minimum of nonnegative quantities.
      refine le_min ?_ ?_
      · rw [powellYuanReducedTrustRegionRadius_eq]
        exact Real.sqrt_nonneg _
      · exact div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
    have ht_le_curvature : t ≤ ‖pgrad‖ / (2 * ‖B‖) := by
      exact min_le_right _ _
    exact
      projectedBarGradientZeroSymCurvatureNonradiusSymGradZeroCore
        (B := B)
        (dHat := dHat)
        (dBar := dBar)
        (symInput := symInput)
        (symGrad := symGrad)
        (pgrad := pgrad)
        (d := d)
        (t := t)
        hgap
        hsymInput_linear
        htransport
        hdBar_le_step
        hdHat_le_step
        ht_nonneg
        ht_le_curvature
        hsymGrad
  · have hlinear :
        ‖symGrad‖ * ‖dBar‖ ≤ -inner ℝ symInput dBar := by
      -- The zero-curvature reduced model attains the full radius-times-gradient decrease.
      simpa [dHat, dBar, Bsym, symInput, symGrad] using
        zeroSymmetrizedLinearDecreaseAtProjectedDirection
          (B := B)
          (g := g)
          (A := A)
          (c := c)
          (Δ := Δ)
          (ξ := ξ)
          (d := d)
          hsol
          hBsym0
          hsymGrad
    have hdelta_le_dBar :
        Δ̄[Δ, A, d] ≤ ‖dBar‖ := by
      simpa [dHat, dBar, Bsym, symInput, symGrad] using
        zeroSymmetrizedCurvature_reducedRadius_le_projectedDirectionNorm
          (B := B)
          (g := g)
          (A := A)
          (c := c)
          (Δ := Δ)
          (ξ := ξ)
          (d := d)
          hsol
          hBsym0
          hsymGrad
    have ht_le_dBar : t ≤ ‖dBar‖ := by
      exact le_trans (min_le_left _ _) hdelta_le_dBar
    exact
      projectedBarGradientZeroSymCurvatureNonradiusSymGradNonzeroCore
        (B := B)
        (dHat := dHat)
        (dBar := dBar)
        (symInput := symInput)
        (symGrad := symGrad)
        (pgrad := pgrad)
        (d := d)
        (t := t)
        hgap
        htransport
        hdBar_le_step
        ht_le_dBar
        hlinear

/-- Helper for Chapter13 Lemma 13.6.4: on the symmetrized radius branch, the theorem-facing
quarter-factor is already controlled by the projected Step-2 decrease plus one operator-product
remainder. -/
private lemma projectedBarGradientRadiusBranchDecrease
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  -- Expose the radius-branch implication before introducing the hypothesis.
  change
    Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖dBar‖
  intro hRadiusSym
  have ht_le_delta : t ≤ Δ̄[Δ, A, d] := min_le_left _ _
  have hdelta_le_two_dBar : Δ̄[Δ, A, d] ≤ 2 * ‖dBar‖ := by
    -- On this branch, the reduced trust-region radius is already controlled by `‖d̄_k‖`.
    simpa [dBar, Bsym, symInput, symGrad] using
      projectedSymmetrizedRadiusScale_le_two_mul_projectedDirectionNorm
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        hRadiusSym
  have hgap :
      ‖symGrad - pgrad‖ ≤ ‖B‖ * ‖dHat‖ := by
    -- The theorem-facing projected gradient differs from the symmetrized one only by the
    -- hat-direction operator-product gap.
    simpa [dHat, Bsym, symInput, symGrad, pgrad] using
      projectedSymmetrizedGradient_normGap
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hpgrad_le :
      ‖pgrad‖ ≤ ‖symGrad‖ + ‖symGrad - pgrad‖ := by
    -- Triangle inequality transfers the quarter-factor from `pgrad` to `symGrad`.
    calc
      ‖pgrad‖ = ‖symGrad - (symGrad - pgrad)‖ := by
        congr 1
        abel_nf
      _ ≤ ‖symGrad‖ + ‖symGrad - pgrad‖ := norm_sub_le _ _
  have hfactor :
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ +
          (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- First convert the theorem-facing factor into the symmetrized radius branch plus one gap.
    calc
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤ (1 / 4 : ℝ) * ‖pgrad‖ * Δ̄[Δ, A, d] := by
        gcongr
      _ ≤ (1 / 4 : ℝ) * ‖pgrad‖ * (2 * ‖dBar‖) := by
        gcongr
      _ = (1 / 2 : ℝ) * ‖pgrad‖ * ‖dBar‖ := by
        ring
      _ ≤ (1 / 2 : ℝ) * (‖symGrad‖ + ‖symGrad - pgrad‖) * ‖dBar‖ := by
        gcongr
      _ = (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ +
            (1 / 2 : ℝ) * ‖symGrad - pgrad‖ * ‖dBar‖ := by
            ring
      _ ≤ (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ +
            (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
            have hgap' :
                (1 / 2 : ℝ) * ‖symGrad - pgrad‖ * ‖dBar‖ ≤
                  (1 / 2 : ℝ) * (‖B‖ * ‖dHat‖) * ‖dBar‖ := by
              gcongr
            simpa [mul_assoc] using add_le_add_left hgap'
  have hlinear :
      (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ ≤ -inner ℝ symInput dBar := by
    -- The symmetrized owner already gives half the Cauchy factor on the radius branch.
    simpa [dBar, Bsym, symInput, symGrad] using
      projectedSymmetrizedRadiusHalfLinearDecrease
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        hRadiusSym
  have htransport :
      -inner ℝ symInput dBar ≤
        -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- Move the symmetrized linear term back to the theorem-facing projected bar gradient.
    simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad] using
      projectedSymmetrizedLinearTransport
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hfactor' :
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ symInput dBar + (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    have hfactorStep :
        (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ + (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤
          -inner ℝ symInput dBar + (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
      calc
        (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ + (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖
            = (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ + (1 / 2 : ℝ) * ‖symGrad‖ * ‖dBar‖ := by
                ring
        _ ≤ (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ + (-inner ℝ symInput dBar) := by
              exact add_le_add_right hlinear ((1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖)
        _ = -inner ℝ symInput dBar + (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
              ring
    exact le_trans hfactor hfactorStep
  have hcore :
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + (3 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    refine le_trans hfactor' ?_
    calc
      -inner ℝ symInput dBar + (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖
          = (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ + (-inner ℝ symInput dBar) := by
              ring
      _ ≤ (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ +
            (-inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖) := by
              exact add_le_add_right htransport ((1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖)
      _ = (-inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖) +
            (1 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
              ring
      _ = -inner ℝ pgrad dBar + (3 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
            ring
  have hcoeff :
      (3 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤
        2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    have hnonneg : 0 ≤ ‖B‖ * ‖dHat‖ * ‖dBar‖ := by positivity
    have hfactor : (3 / 2 : ℝ) ≤ 2 := by
      norm_num
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hfactor hnonneg
  have hcoeff' :
      -inner ℝ pgrad dBar + (3 / 2 : ℝ) * ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    simpa [add_assoc, add_left_comm, add_comm] using
      add_le_add_right hcoeff (-inner ℝ pgrad dBar)
  exact le_trans hcore hcoeff'

/-- Helper for Chapter13 Lemma 13.6.4: on the positive-curvature nonradius branch, the
symmetrized Cauchy scale is exactly the curvature-controlled factor
`‖symGrad‖ / (2 * ‖Bsym‖)`. -/
private lemma projectedPositiveCurvatureBranchScale
    (Δ : ℝ) (A : Jacobian) (d symGrad : Point) (Bsym : HessianApproximation)
    (hNonradius : ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖))
    (hBsym_pos : 0 < ‖Bsym‖) :
    let tSym := ‖symGrad‖ / (2 * ‖Bsym‖)
    min (Δ̄[Δ, A, d]) tSym = tSym ∧ 0 ≤ tSym ∧ tSym < Δ̄[Δ, A, d] := by
  let tSym := ‖symGrad‖ / (2 * ‖Bsym‖)
  refine ⟨?_, ?_, ?_⟩
  · -- The nonradius hypothesis pins the reduced Cauchy scale to the curvature branch.
    exact min_eq_right (le_of_lt (lt_of_not_ge hNonradius))
  · -- The curvature branch scale is nonnegative because both numerator and denominator are.
    exact div_nonneg (norm_nonneg _) (by positivity)
  · -- Re-expose the strict branch inequality for downstream scalar rewrites.
    simpa [tSym] using lt_of_not_ge hNonradius

/-- Helper for Chapter13 Lemma 13.6.4: once the nonradius branch scale is frozen, the existing
symmetrized reduced-model Cauchy decrease already gives the exact owner-side three-quarter
decrease on that branch. -/
private lemma projectedPositiveCurvatureSymmetrizedOwnerCauchyDecrease
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      (3 / 4 : ℝ) * ‖symGrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
        -(inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  -- Expose the nonradius branch hypotheses before specializing the generic symmetrized
  -- Cauchy-decrease lemma.
  change
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      (3 / 4 : ℝ) * ‖symGrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
        -(inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar))
  intro hNonradius hBsym_pos
  rcases
      projectedPositiveCurvatureBranchScale
        (Δ := Δ)
        (A := A)
        (d := d)
        (symGrad := symGrad)
        (Bsym := Bsym)
        hNonradius
        hBsym_pos with
    ⟨htSym_eq, _htSym_nonneg, _htSym_lt_delta⟩
  have hcauchy :=
    projectedReducedSymmetricOwner_cauchyDecrease
      (B := B)
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      hsol
  -- Reuse the already-proved symmetrized owner decrease after replacing `tSym` by the
  -- nonradius branch scale.
  dsimp [dHat, dBar, Bsym, symInput, symGrad] at hcauchy ⊢
  rw [htSym_eq] at hcauchy
  exact hcauchy

/-- Helper for Chapter13 Lemma 13.6.4: on the positive-curvature nonradius branch, the
symmetrized curvature scale is at most twice the norm of the actual reduced Step-2 direction. -/
private lemma projectedPositiveCurvatureBranchScale_le_two_mul_projectedDirectionNorm
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      ‖symGrad‖ / (2 * ‖Bsym‖) ≤ 2 * ‖dBar‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  change
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      ‖symGrad‖ / (2 * ‖Bsym‖) ≤ 2 * ‖dBar‖
  intro hNonradius hBsym_pos
  by_cases hsymGrad : symGrad = 0
  · -- A vanishing symmetrized gradient collapses the curvature scale immediately.
    simp [hsymGrad]
  · have howner :
        (3 / 4 : ℝ) * ‖symGrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
          -(inner ℝ symInput dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
      -- Freeze the owner-side Cauchy decrease at the positive-curvature nonradius branch scale.
      simpa [dHat, dBar, Bsym, symInput, symGrad] using
        projectedPositiveCurvatureSymmetrizedOwnerCauchyDecrease
          (B := B)
          (g := g)
          (A := A)
          (c := c)
          (Δ := Δ)
          (ξ := ξ)
          (d := d)
          hsol
          hNonradius
          hBsym_pos
    have hprojected :
        inner ℝ symInput dBar = inner ℝ symGrad dBar := by
      -- The tangential Step-2 direction only sees the projected symmetrized gradient.
      simpa [dHat, dBar, Bsym, symInput, symGrad] using
        symmetrizedInput_inner_projectedDirection_eq
          (B := B)
          (g := g)
          (A := A)
          (d := d)
    have hlinear_upper :
        -inner ℝ symInput dBar ≤ ‖symGrad‖ * ‖dBar‖ := by
      -- Cauchy-Schwarz controls the linear owner term on the actual reduced direction.
      rw [hprojected]
      calc
        -inner ℝ symGrad dBar ≤ |inner ℝ symGrad dBar| := by
          exact neg_le_abs _
        _ ≤ ‖symGrad‖ * ‖dBar‖ := by
          simpa [mul_comm] using abs_real_inner_le_norm symGrad dBar
    have hquad_abs :
        |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| ≤
          (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
      have hinner_abs :
          |inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| ≤
            ‖dBar‖ * ‖Matrix.toEuclideanLin Bsym dBar‖ := by
        simpa [mul_comm] using
          abs_real_inner_le_norm dBar (Matrix.toEuclideanLin Bsym dBar)
      have hmulvec :
          ‖Matrix.toEuclideanLin Bsym dBar‖ ≤ ‖Bsym‖ * ‖dBar‖ := by
        simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (A := Bsym) dBar
      calc
        |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)|
            = (1 / 2 : ℝ) * |inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| := by
                rw [abs_mul, abs_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖dBar‖ * ‖Matrix.toEuclideanLin Bsym dBar‖) := by
              gcongr
        _ ≤ (1 / 2 : ℝ) * (‖dBar‖ * (‖Bsym‖ * ‖dBar‖)) := by
              gcongr
        _ = (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
              ring
    have hquad_upper :
        -(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤
          (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
      calc
        -(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)
            = -((1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
                ring
        _ ≤ |(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)| := by
              exact neg_le_abs _
        _ ≤ (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := hquad_abs
    have hmodel_upper :
        -(inner ℝ symInput dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) ≤
          ‖symGrad‖ * ‖dBar‖ +
            (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
      -- Bound the owner value by the linear pairing plus one quadratic norm term.
      calc
        -(inner ℝ symInput dBar +
            (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar))
            = -inner ℝ symInput dBar +
                (-(1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar)) := by
                  ring
        _ ≤ ‖symGrad‖ * ‖dBar‖ +
              (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
                exact add_le_add hlinear_upper hquad_upper
    have hbound :
        (3 / 4 : ℝ) * ‖symGrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
          ‖symGrad‖ * ‖dBar‖ +
            (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
      exact le_trans howner hmodel_upper
    have hden_pos : 0 < 2 * ‖Bsym‖ := by positivity
    let s : ℝ := ‖symGrad‖ / (2 * ‖Bsym‖)
    have hsymGrad_eq :
        ‖symGrad‖ = 2 * ‖Bsym‖ * s := by
      dsimp [s]
      field_simp [hden_pos.ne']
    have hboundScale :
        (3 / 2 : ℝ) * ‖Bsym‖ * s ^ (2 : ℕ) ≤
          2 * ‖Bsym‖ * s * ‖dBar‖ +
            (1 / 2 : ℝ) * (‖Bsym‖ * ‖dBar‖ ^ (2 : ℕ)) := by
      rw [show ‖symGrad‖ / (2 * ‖Bsym‖) = s by rfl, hsymGrad_eq] at hbound
      nlinarith [hbound]
    have hnormalized :
        3 * s ^ (2 : ℕ) ≤ 4 * s * ‖dBar‖ + ‖dBar‖ ^ (2 : ℕ) := by
      have hscaled :
          ‖Bsym‖ * (3 * s ^ (2 : ℕ)) ≤
            ‖Bsym‖ * (4 * s * ‖dBar‖ + ‖dBar‖ ^ (2 : ℕ)) := by
        nlinarith [hboundScale]
      exact le_of_mul_le_mul_left hscaled hBsym_pos
    have hs_nonneg : 0 ≤ s := by
      -- The symmetrized curvature scale is nonnegative because it is a norm divided by a
      -- positive denominator.
      dsimp [s]
      exact div_nonneg (norm_nonneg _) (le_of_lt hden_pos)
    have hs_le : s ≤ 2 * ‖dBar‖ := by
      by_contra hs_gt
      have hs_lt : 2 * ‖dBar‖ < s := by
        exact lt_of_not_ge hs_gt
      have hstrict :
          4 * s * ‖dBar‖ + ‖dBar‖ ^ (2 : ℕ) < 3 * s ^ (2 : ℕ) := by
        nlinarith [hs_lt, hs_nonneg, norm_nonneg dBar]
      exact (not_lt_of_ge hnormalized) hstrict
    rw [show ‖symGrad‖ / (2 * ‖Bsym‖) = s by rfl]
    exact hs_le

/-- Helper for Chapter13 Lemma 13.6.4: on the positive-curvature nonradius branch, the
symmetrized/theorem-facing gradient gap at the symmetrized curvature scale already contracts to
the projected-direction operator tail before the final `‖d̄_k‖ ≤ ‖d_k‖` step. -/
private lemma projectedPositiveCurvatureNonradiusGapScale_le_projectedError
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      ‖symGrad - pgrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
        2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  change
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      ‖symGrad - pgrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
        2 * ‖B‖ * ‖dHat‖ * ‖dBar‖
  intro hNonradius hBsym_pos
  have hgap :
      ‖symGrad - pgrad‖ ≤ ‖B‖ * ‖dHat‖ := by
    -- The theorem-facing projected gradient differs from the symmetrized one by one
    -- hat-direction operator-product term.
    simpa [dHat, Bsym, symInput, symGrad, pgrad] using
      projectedSymmetrizedGradient_normGap
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hscale :
      ‖symGrad‖ / (2 * ‖Bsym‖) ≤ 2 * ‖dBar‖ := by
    -- Spend the nonradius positive-curvature branch only to control the symmetrized scale.
    simpa [dHat, dBar, Bsym, symInput, symGrad] using
      projectedPositiveCurvatureBranchScale_le_two_mul_projectedDirectionNorm
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        hNonradius
        hBsym_pos
  calc
    ‖symGrad - pgrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖))
        ≤ (‖B‖ * ‖dHat‖) * (2 * ‖dBar‖) := by
            gcongr
    _ = 2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
          ring

/-- Helper for Chapter13 Lemma 13.6.4: on the positive-curvature nonradius branch, the
symmetrized/theorem-facing gradient gap at the symmetrized curvature scale contracts to the same
full-step operator-product remainder used in the theorem-facing target. -/
private lemma projectedPositiveCurvatureNonradiusGapScale_le_fullStepError
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      ‖symGrad - pgrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
        2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  change
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      ‖symGrad - pgrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
        2 * ‖B‖ * ‖dHat‖ * ‖d‖
  intro hNonradius hBsym_pos
  have hgapBar :
      ‖symGrad - pgrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖)) ≤
        2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- First isolate the branch-scale gap on the projected Step-2 direction itself.
    simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad] using
      projectedPositiveCurvatureNonradiusGapScale_le_projectedError
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        hNonradius
        hBsym_pos
  have hdBar_le_step : ‖dBar‖ ≤ ‖d‖ := by
    -- Contract the tangential Step-2 direction only at the theorem-facing tail.
    simpa [dBar] using
      projectedDirection_norm_le_stepNorm
        (A := A)
        (d := d)
  calc
    ‖symGrad - pgrad‖ * (‖symGrad‖ / (2 * ‖Bsym‖))
        ≤ 2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ := hgapBar
    _ ≤ 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
          gcongr

/-- Helper for Chapter13 Lemma 13.6.4: pairing the symmetrized owner gradient with the
theorem-facing projected bar gradient is exactly the norm square plus the fixed-ray skew
correction. -/
private lemma symmetrizedProjectedBarGradientPairing_eq_normSq_add_skewRay
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (_hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let skewRay :=
      (1 / 2 : ℝ) *
        (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
          inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
    inner ℝ symGrad pgrad = ‖pgrad‖ ^ (2 : ℕ) + skewRay := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let skewRay :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
        inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
  have hprojected :
      inner ℝ symInput pgrad = inner ℝ symGrad pgrad := by
    -- First delete the range component of the symmetrized owner against the projected bar
    -- gradient.
    simpa [dHat, pgrad, Bsym, symInput, symGrad] using
      symmetrizedInput_inner_projectedBarGradient_eq
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        _hsol
  have htranspose_apply :
      Matrix.toEuclideanLin B.transpose = LinearMap.adjoint (Matrix.toEuclideanLin B) := by
    -- The transpose action is the adjoint on the Euclidean carrier.
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := B))
  have htranspose_pair :
      inner ℝ (Matrix.toEuclideanLin B.transpose dHat) pgrad =
        inner ℝ dHat (Matrix.toEuclideanLin B pgrad) := by
    -- Convert the transpose contribution back to the original matrix pairing.
    rw [htranspose_apply]
    exact LinearMap.adjoint_inner_left (Matrix.toEuclideanLin B) pgrad dHat
  have hsymInput :
      inner ℝ symInput pgrad =
        inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad) := by
    -- Expand the symmetrized Hessian once and separate the two half-shifted pairings.
    dsimp [symInput, Bsym]
    calc
      inner ℝ (g + Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) dHat) pgrad
          = inner ℝ
              (g +
                (1 / 2 : ℝ) •
                  (Matrix.toEuclideanLin B dHat + Matrix.toEuclideanLin B.transpose dHat))
              pgrad := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
                  Matrix.smul_mulVec, WithLp.toLp_add, WithLp.toLp_smul]
      _ = inner ℝ g pgrad +
            (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin B dHat) pgrad +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad) := by
              rw [inner_add_left, inner_smul_left, inner_add_left, htranspose_pair]
              simp
              ring_nf
      _ = inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad +
            (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad) := by
              rw [inner_add_left, inner_smul_left]
              simp
  have hhalfShifted :
      inner ℝ (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat) pgrad +
          (1 / 2 : ℝ) * inner ℝ dHat (Matrix.toEuclideanLin B pgrad) =
        ‖pgrad‖ ^ (2 : ℕ) + skewRay := by
    -- Then rewrite the half-shifted pairing to the exact norm-square-plus-skew form.
    simpa [dHat, pgrad, skewRay] using
      halfShiftedProjectedBarGradientPairing_eq_normSq_add_skewCorrection
        (g := g)
        (B := B)
        (A := A)
        (d := d)
  -- Combine the projection rewrite with the exact half-shifted pairing identity.
  exact hprojected.symm.trans (hsymInput.trans hhalfShifted)

/-- Helper for Chapter13 Lemma 13.6.4: the fixed-ray skew correction is controlled directly by
the symmetrized/projected gradient gap on the theorem-facing Cauchy scale. -/
private lemma projectedPositiveCurvatureNonradiusSkewRayGapBridge
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let skewRay :=
      (1 / 2 : ℝ) *
        (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
          inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
    (-(t * ‖pgrad‖⁻¹) * skewRay ≤ t * ‖symGrad - pgrad‖) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let skewRay :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
        inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
  have hexact :
      inner ℝ symGrad pgrad = ‖pgrad‖ ^ (2 : ℕ) + skewRay := by
    -- Rewrite the symmetrized/projected pairing to the exact fixed-ray normal form.
    simpa [dHat, pgrad, Bsym, symInput, symGrad, skewRay] using
      symmetrizedProjectedBarGradientPairing_eq_normSq_add_skewRay
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hpair :
      ‖pgrad‖ ^ (2 : ℕ) - ‖symGrad - pgrad‖ * ‖pgrad‖ ≤ inner ℝ symGrad pgrad := by
    -- The exact fixed-ray pairing still sits above the norm square up to one explicit gap term.
    simpa [dHat, pgrad, Bsym, symInput, symGrad] using
      symmetrizedProjectedBarGradientPairing_ge_sq_sub_gap
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hskew :
      -skewRay ≤ ‖symGrad - pgrad‖ * ‖pgrad‖ := by
    -- Comparing the exact pairing with the gap lower bound isolates the signed skew correction.
    rw [hexact] at hpair
    have hpair' :
        -(‖symGrad - pgrad‖ * ‖pgrad‖) ≤ skewRay := by
      have hsub := sub_le_sub_right hpair (‖pgrad‖ ^ (2 : ℕ))
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
    simpa using neg_le_neg hpair'
  by_cases hpgrad : pgrad = 0
  · have hdelta_nonneg : 0 ≤ Δ̄[Δ, A, d] := by
      rw [powellYuanReducedTrustRegionRadius_eq]
      exact Real.sqrt_nonneg _
    have ht_zero : t = 0 := by
      -- The theorem-facing Cauchy scale vanishes together with the projected bar gradient.
      simp [t, hpgrad, hdelta_nonneg]
    calc
      -(t * ‖pgrad‖⁻¹) * skewRay = 0 := by
        simp [ht_zero]
      _ ≤ t * ‖symGrad - pgrad‖ := by
            simp [ht_zero]
  · have hpgrad_norm_ne : ‖pgrad‖ ≠ 0 := norm_ne_zero_iff.mpr hpgrad
    have ht_nonneg : 0 ≤ t := by
      -- The theorem-facing Cauchy scale is the minimum of nonnegative quantities.
      refine le_min ?_ ?_
      · rw [powellYuanReducedTrustRegionRadius_eq]
        exact Real.sqrt_nonneg _
      · exact div_nonneg (norm_nonneg _) (by positivity)
    have hfactor_nonneg : 0 ≤ t * ‖pgrad‖⁻¹ := by
      positivity
    have hmul :
        (t * ‖pgrad‖⁻¹) * (-skewRay) ≤
          (t * ‖pgrad‖⁻¹) * (‖symGrad - pgrad‖ * ‖pgrad‖) := by
      -- Multiply the signed skew bound by the nonnegative theorem-facing Cauchy factor.
      exact mul_le_mul_of_nonneg_left hskew hfactor_nonneg
    have hscale :
        (t * ‖pgrad‖⁻¹) * (‖symGrad - pgrad‖ * ‖pgrad‖) =
          t * ‖symGrad - pgrad‖ := by
      -- Cancel the nonzero `‖pgrad‖` factor explicitly instead of asking `field_simp` to
      -- normalize the whole gap term.
      calc
        (t * ‖pgrad‖⁻¹) * (‖symGrad - pgrad‖ * ‖pgrad‖)
            = (t * ‖symGrad - pgrad‖) * (‖pgrad‖⁻¹ * ‖pgrad‖) := by
                ac_rfl
        _ = (t * ‖symGrad - pgrad‖) * 1 := by
              rw [inv_mul_cancel₀ hpgrad_norm_ne]
        _ = t * ‖symGrad - pgrad‖ := by
              ring
    -- Rewrite the left-hand factor to the exact signed skew term and cancel the norm factor on
    -- the right.
    calc
      -(t * ‖pgrad‖⁻¹) * skewRay
          = (t * ‖pgrad‖⁻¹) * (-skewRay) := by
              ring
      _ ≤ (t * ‖pgrad‖⁻¹) * (‖symGrad - pgrad‖ * ‖pgrad‖) := hmul
      _ = t * ‖symGrad - pgrad‖ := hscale

/-- Helper for Chapter13 Lemma 13.6.4: the fixed-ray symmetrized comparison and the projected
 gradient-gap pairing already freeze the positive-curvature nonradius branch in the theorem-facing
 normal form `-⟪symInput,d̄⟫ - quadBar + t * ‖symGrad - pgrad‖`. -/
private lemma projectedPositiveCurvatureNonradiusGapNormalFormScalar
    {lhs projectedLinear skewBar quadBar skewTail gapTail symLinear : ℝ}
    (htrial :
      lhs ≤ -projectedLinear - (skewBar + quadBar + skewTail))
    (hlinear : symLinear = projectedLinear + skewBar)
    (hskew : -skewTail ≤ gapTail) :
    lhs ≤ -symLinear - quadBar + gapTail := by
  linarith [htrial, hskew, hlinear]

/-- Helper for Chapter13 Lemma 13.6.4: the fixed-ray symmetrized comparison and the projected
 gradient-gap pairing already freeze the positive-curvature nonradius branch in the theorem-facing
 normal form `-⟪symInput,d̄⟫ - quadBar + t * ‖symGrad - pgrad‖`. -/
private lemma projectedPositiveCurvatureNonradiusGapNormalForm
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
    (3 / 4 : ℝ) * ‖pgrad‖ * t ≤
      -inner ℝ symInput dBar - quadBar + t * ‖symGrad - pgrad‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
  let skewBar :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
        inner ℝ (Matrix.toEuclideanLin B dHat) dBar)
  let skewRay :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
        inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
  have htrial :
      (3 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar - (skewBar + quadBar + (t * ‖pgrad‖⁻¹) * skewRay) := by
    -- Start from the exact theorem-facing three-quarter decrease on the fixed projected ray.
    simpa [dHat, dBar, pgrad, t, skewBar, quadBar, skewRay] using
      projectedHalfShiftedTrial_threeQuarterDecrease
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hlinear :
      inner ℝ symInput dBar = inner ℝ pgrad dBar + skewBar := by
    -- Rewrite the symmetrized owner back to the projected-bar-gradient linear normal form.
    simpa [dHat, dBar, pgrad, Bsym, symInput, skewBar] using
      projectedSymmetrizedLinear_eq_projectedBarGradient_add_skew
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  have hskew :
      -(t * ‖pgrad‖⁻¹) * skewRay ≤ t * ‖symGrad - pgrad‖ := by
    -- Convert the signed fixed-ray correction directly into the theorem-facing gradient gap.
    simpa [dHat, pgrad, t, Bsym, symInput, symGrad, skewRay] using
      projectedPositiveCurvatureNonradiusSkewRayGapBridge
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hskewTail :
      -((t * ‖pgrad‖⁻¹) * skewRay) ≤ t * ‖symGrad - pgrad‖ := by
    simpa [neg_mul, mul_assoc] using hskew
  exact
    projectedPositiveCurvatureNonradiusGapNormalFormScalar
      (projectedLinear := inner ℝ pgrad dBar)
      (symLinear := inner ℝ symInput dBar)
      (skewBar := skewBar)
      (quadBar := quadBar)
      (skewTail := (t * ‖pgrad‖⁻¹) * skewRay)
      (gapTail := t * ‖symGrad - pgrad‖)
      htrial
      hlinear
      hskewTail

/-- Helper for Chapter13 Lemma 13.6.4: before spending any gradient-gap transport, the
positive-curvature nonradius branch already has the exact signed fixed-ray normal form
`-⟪symInput,d̄⟫ - quadBar - ((t * ‖pgrad‖⁻¹) * skewRay)`. -/
private lemma projectedPositiveCurvatureNonradiusExactNormalForm
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
    let skewRay :=
      (1 / 2 : ℝ) *
        (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
          inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
    (3 / 4 : ℝ) * ‖pgrad‖ * t ≤
      -inner ℝ symInput dBar - quadBar - ((t * ‖pgrad‖⁻¹) * skewRay) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
  let skewBar :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
        inner ℝ (Matrix.toEuclideanLin B dHat) dBar)
  let skewRay :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B pgrad) -
        inner ℝ (Matrix.toEuclideanLin B dHat) pgrad)
  have htrial :
      (3 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar - (skewBar + quadBar + (t * ‖pgrad‖⁻¹) * skewRay) := by
    -- Start from the fixed-ray three-quarter decrease before transporting the linear term.
    simpa [dHat, dBar, pgrad, t, skewBar, quadBar, skewRay] using
      projectedHalfShiftedTrial_threeQuarterDecrease
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hlinear :
      inner ℝ symInput dBar = inner ℝ pgrad dBar + skewBar := by
    -- Rewrite the owner linear term once while keeping the signed skew-ray tail untouched.
    simpa [dHat, dBar, pgrad, Bsym, symInput, skewBar] using
      projectedSymmetrizedLinear_eq_projectedBarGradient_add_skew
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  calc
    (3 / 4 : ℝ) * ‖pgrad‖ * t
        ≤ -inner ℝ pgrad dBar - (skewBar + quadBar + (t * ‖pgrad‖⁻¹) * skewRay) := htrial
    _ = -inner ℝ symInput dBar - quadBar - ((t * ‖pgrad‖⁻¹) * skewRay) := by
          rw [hlinear]
          ring

/-- Helper for Chapter13 Lemma 13.6.4: once the exact fixed-ray tail is paid, the remaining
three-quarter decrease collapses deterministically to the quarter decrease used downstream. -/
private lemma projectedPositiveCurvatureNonradiusQuarterCloseScalar
    {pgradNorm t owner quadBar tail err : ℝ}
    (hpgradNorm_nonneg : 0 ≤ pgradNorm)
    (ht_nonneg : 0 ≤ t)
    (hExact :
      (3 / 4 : ℝ) * pgradNorm * t ≤ -owner - quadBar - tail)
    (hTail : -tail ≤ quadBar + err) :
    (1 / 4 : ℝ) * pgradNorm * t ≤ -owner + err := by
  -- After the exact tail payment is isolated, the quarter-factor close is pure scalar algebra.
  nlinarith


/-- Helper for Chapter13 Lemma 13.6.4: the symmetrized reduced owner at the actual projected
Step-2 direction rewrites directly to the theorem-facing `quadBar` normal form. -/
private lemma symmetrizedQuadratic_eq_quadBar
    (B : HessianApproximation) (A : Jacobian) (d : Point) :
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
    (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) = quadBar := by
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
  have htranspose_apply :
      Matrix.toEuclideanLin B.transpose = LinearMap.adjoint (Matrix.toEuclideanLin B) := by
    -- The transpose action is the adjoint on the Euclidean carrier.
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := B))
  have htranspose_quadratic :
      inner ℝ dBar (Matrix.toEuclideanLin B.transpose dBar) =
        inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
    -- A real quadratic form agrees with its transpose pairing on the same vector.
    rw [htranspose_apply]
    simpa [real_inner_comm] using
      (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin B) dBar dBar)
  -- Expand the symmetrized Hessian once, then collapse the transpose contribution back to the
  -- original quadratic owner.
  dsimp [Bsym, quadBar]
  calc
    (1 / 2 : ℝ) *
        inner ℝ dBar (Matrix.toEuclideanLin ((1 / 2 : ℝ) • (B + B.transpose)) dBar)
        =
      (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B.transpose dBar)) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
              Matrix.smul_mulVec, WithLp.toLp_add, WithLp.toLp_smul, inner_add_right,
              inner_smul_right]
    _ = (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar) := by
          rw [htranspose_quadratic]
          ring
    _ = quadBar := by
          rfl

/-- Helper for Chapter13 Lemma 13.6.4: comparing the symmetrized reduced owner against the zero
competitor already yields the theorem-facing sign condition `⟪symInput,d̄⟫ + quadBar ≤ 0`. -/
private lemma projectedSymmetrizedOwnerAtZero_theoremForm
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
    inner ℝ symInput dBar + quadBar ≤ 0 := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
  have hzero :
      inner ℝ symInput dBar +
          (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) ≤ 0 := by
    -- First reuse the zero-comparison on the symmetrized owner surface.
    simpa [dHat, dBar, Bsym, symInput] using
      projectedReducedSymmetrizedOwnerAtZero_nonpos
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hquadratic :
      (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin Bsym dBar) = quadBar := by
    -- Then rewrite the symmetrized quadratic term to the theorem-facing `quadBar`.
    simpa [dBar, Bsym, quadBar] using
      symmetrizedQuadratic_eq_quadBar
        (B := B)
        (A := A)
        (d := d)
  rw [hquadratic] at hzero
  exact hzero

/-- Helper for Chapter13 Lemma 13.6.4: the stronger reduced-model monotonicity also transports to
the symmetrized owner spelling as `⟪symInput,d̄⟫ + 2 * quadBar ≤ 0`. -/
private lemma projectedSymmetrizedOwnerMonotoneToZero_theoremForm
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
    inner ℝ symInput dBar + 2 * quadBar ≤ 0 := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := P̄ḡ[g, B, A, d]
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let skewBar :=
    (1 / 2 : ℝ) *
      (inner ℝ dHat (Matrix.toEuclideanLin B dBar) -
        inner ℝ (Matrix.toEuclideanLin B dHat) dBar)
  let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
  have hmono :
      inner ℝ pgrad dBar + skewBar + 2 * quadBar ≤ 0 := by
    -- Start from the theorem-facing half-shifted monotonicity normal form.
    simpa [dHat, dBar, pgrad, skewBar, quadBar] using
      projectedReducedModelMonotoneToZero_normal_form
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hlinear :
      inner ℝ symInput dBar = inner ℝ pgrad dBar + skewBar := by
    -- Rewrite the symmetrized owner linear term to the theorem-facing projected-bar-gradient form.
    simpa [dHat, dBar, pgrad, Bsym, symInput, skewBar] using
      projectedSymmetrizedLinear_eq_projectedBarGradient_add_skew
        (B := B)
        (g := g)
        (A := A)
        (d := d)
  -- Replace the owner linear term once, then reuse the already proved theorem-facing monotonicity.
  calc
    inner ℝ symInput dBar + 2 * quadBar
        = inner ℝ pgrad dBar + skewBar + 2 * quadBar := by
            rw [hlinear]
    _ ≤ 0 := hmono

/-- Helper for Chapter13 Lemma 13.6.4: the positive-curvature nonradius branch should first be
closed on the symmetrized linear surface, before spending the final transport back to
`P̄_k ḡ_k`. -/
private lemma projectedPositiveCurvatureNonradiusSymmetrizedQuarterDecrease
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ symInput dBar + ‖B‖ * ‖dHat‖ * ‖d‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  dsimp only
  intro _ _
  -- Comparing the objective only against zero cannot control a negative
  -- quadratic form. Use both ends of a chord through the projected trial.
  have hBn : ‖Bsym‖ ≤ ‖B‖ := by
    have htr : ‖B.transpose‖ = ‖B‖ := by
      simpa using Matrix.l2_opNorm_conjTranspose (A := B)
    dsimp [Bsym]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h := norm_add_le B B.transpose
    rw [htr] at h
    linarith
  have hQ (x : Point) :
      |inner ℝ x (Matrix.toEuclideanLin Bsym x)| ≤ ‖B‖ * ‖x‖ ^ 2 := by
    have hmul : ‖Matrix.toEuclideanLin Bsym x‖ ≤ ‖Bsym‖ * ‖x‖ := by
      simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (A := Bsym) x
    calc
      _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin Bsym x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖B‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (hmul.trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hgap : ‖symGrad - pgrad‖ ≤ ‖B‖ * ‖dHat‖ :=
    projectedSymmetrizedGradient_normGap B g A d
  have hpair : ‖pgrad‖ ^ 2 - ‖B‖ * ‖dHat‖ * ‖pgrad‖ ≤ inner ℝ symInput pgrad := by
    calc
      _ ≤ ‖pgrad‖ ^ 2 - ‖symGrad - pgrad‖ * ‖pgrad‖ :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right hgap (norm_nonneg _)) _
      _ ≤ inner ℝ symGrad pgrad :=
        symmetrizedProjectedBarGradientPairing_ge_sq_sub_gap B g A d
      _ = _ := (symmetrizedInput_inner_projectedBarGradient_eq B g A c Δ ξ d hsol).symm
  have hHat : ‖dHat‖ ≤ ‖d‖ := hatDirection_norm_le_stepNorm A d
  have hmain := TrustRegion.linear_cauchy_decrease_of_pairing
    (g := symInput) (D := ‖dHat‖) (norm_nonneg B) hQ
    (projector_apply_mem_rangeOrthogonal A d)
    (projectedDirection_norm_le_reducedRadius B g A c Δ ξ d hsol)
    (fun z hz hn => projectedReducedSymmetricComparison B g A c Δ ξ d z hsol hz hn)
    (projectedBarGradient_mem_rangeOrthogonal g B A d) hpair
  apply hmain.trans
  apply add_le_add le_rfl
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hHat (by positivity)

/-- Helper for Chapter13 Lemma 13.6.4: the positive-curvature nonradius branch should be closed
directly in the theorem-facing variables, rather than through the stale symmetrized-linear
intermediate with the false quadratic sign. -/
private lemma projectedBarGradientPositiveCurvatureNonradiusDecrease
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  let quadBar := (1 / 2 : ℝ) * inner ℝ dBar (Matrix.toEuclideanLin B dBar)
  -- Expose the theorem-facing positive-curvature nonradius branch before packaging the
  -- owner-side reductions.
  change
    ¬ Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖) →
      0 < ‖Bsym‖ →
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖
  intro hNonradius hBsym_pos
  have htransport :
      -inner ℝ symInput dBar ≤
        -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- Spend the symmetrized-to-theorem-facing linear transport only once.
    simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad] using
      projectedSymmetrizedLinearTransport
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hsymCore :
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ symInput dBar + ‖B‖ * ‖dHat‖ * ‖d‖ := by
    -- Route correction: isolate the positive-curvature nonradius frontier on the symmetrized
    -- linear surface before converting back to `pgrad`.
    simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad, t] using
      projectedPositiveCurvatureNonradiusSymmetrizedQuarterDecrease
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        hNonradius
        hBsym_pos
  have hcore :
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖d‖ + ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
    -- After the symmetrized quarter decrease is in place, one linear transport completes the
    -- theorem-facing reduced-direction estimate.
    linarith [hsymCore, htransport]
  have hcontract :
      -inner ℝ pgrad dBar + ‖B‖ * ‖dHat‖ * ‖d‖ + ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
    -- Contract the remaining projected-direction tail to the full-step norm only at the last
    -- theorem-facing line.
    have hdBar_le_step : ‖dBar‖ ≤ ‖d‖ := by
      simpa [dBar] using projectedDirection_norm_le_stepNorm (A := A) (d := d)
    have hprod_nonneg : 0 ≤ ‖B‖ * ‖dHat‖ := by
      positivity
    have htail :
        ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdBar_le_step hprod_nonneg
    linarith
  exact le_trans hcore hcontract

/-- Helper for Chapter13 Lemma 13.6.4: the theorem-facing projected-bar-gradient quarter decrease
is already available on the radius and zero-curvature branches, and the positive-curvature
nonradius branch is now routed only through the symmetrized owner transport. -/
private lemma projectedBarGradientHalfShiftedCauchyDecrease
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
      -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  by_cases hRadiusSym : Δ̄[Δ, A, d] ≤ ‖symGrad‖ / (2 * ‖Bsym‖)
  · have hradius :
        (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
          -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ := by
      -- The radius branch already supplies the theorem-facing quarter decrease before the final
      -- contraction from `d̄_k` to the full step.
      simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad, t] using
        projectedBarGradientRadiusBranchDecrease
          (B := B)
          (g := g)
          (A := A)
          (c := c)
          (Δ := Δ)
          (ξ := ξ)
          (d := d)
          hsol
          hRadiusSym
    have hdBar_le_step : ‖dBar‖ ≤ ‖d‖ := by
      -- The projected Step-2 direction is a contraction of the full step.
      simpa [dBar] using
        projectedDirection_norm_le_stepNorm
          (A := A)
          (d := d)
    have hcontract :
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖dBar‖ ≤
          -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
      gcongr
    exact le_trans hradius hcontract
  · by_cases hBsym : ‖Bsym‖ = 0
    · -- The degenerate zero-curvature nonradius branch is already available in full-step form.
      simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad, t] using
        projectedBarGradientZeroSymCurvatureNonradius
          (B := B)
          (g := g)
          (A := A)
          (c := c)
          (Δ := Δ)
          (ξ := ξ)
          (d := d)
          hsol
          hBsym
          hRadiusSym
    · have hBsym_pos : 0 < ‖Bsym‖ := by
        exact lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hBsym)
      -- Route correction: the positive-curvature nonradius branch now closes directly in the
      -- theorem-facing variables.
      simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad, t] using
        projectedBarGradientPositiveCurvatureNonradiusDecrease
          (B := B)
          (g := g)
          (A := A)
          (c := c)
          (Δ := Δ)
          (ξ := ξ)
          (d := d)
          hsol
          hRadiusSym
          hBsym_pos

/-- Helper for Chapter13 Lemma 13.6.4: once the projected-bar-gradient quarter decrease is
available uniformly across the branch split, only the theorem-core normalization and the final
hat-error absorption remain. -/
private lemma projectedPredictedReductionCore_le_negQuarter_add_hatError
    (B : HessianApproximation) (g : Point) (A : Jacobian) (c : ConstraintPoint)
    (Δ ξ : ℝ) (d : Point)
    (hsol : IsCdtSolution B g A c Δ ξ d) :
    let lam := powellYuanStageMultiplier g B A d
    let dHat := powellYuanHatDirection (P̄[A]) d
    let dBar := Matrix.toEuclideanLin (P̄[A]) d
    let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
    let symInput := g + Matrix.toEuclideanLin Bsym dHat
    let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
    let pgrad := P̄ḡ[g, B, A, d]
    let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
    (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
      -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
          (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat)) +
        7 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
  let lam := powellYuanStageMultiplier g B A d
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let Bsym : HessianApproximation := ((1 / 2 : ℝ) • (B + B.transpose))
  let symInput := g + Matrix.toEuclideanLin Bsym dHat
  let symGrad := Matrix.toEuclideanLin (P̄[A]) symInput
  let pgrad := P̄ḡ[g, B, A, d]
  let t := min (Δ̄[Δ, A, d]) (‖pgrad‖ / (2 * ‖B‖))
  have hcore :
      (inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
          (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) =
        inner ℝ pgrad dBar -
          (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) := by
    -- First normalize the theorem core to the theorem-facing projected shifted-gradient pairing.
    simpa [lam, dHat, dBar, pgrad] using
      predictedReductionCore_eq_projectedBarGradientPairing_sub_hatError
        (g := g) (B := B) (A := A) (d := d)
  have hpgrad :
      (1 / 4 : ℝ) * ‖pgrad‖ * t ≤
        -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
    -- Consume the branch split only once at the projected-bar-gradient level.
    simpa [dHat, dBar, Bsym, symInput, symGrad, pgrad, t] using
      projectedBarGradientHalfShiftedCauchyDecrease
        (B := B)
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
  have hBdHat' :
      -(‖B‖ * ‖dHat‖ * ‖d‖) ≤
        (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) := by
    -- Keep the explicit `B_k d̂_k` term as one absorbable operator-product error.
    have hBdHat :
        -(1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) ≤
          ‖B‖ * ‖dHat‖ * ‖d‖ := by
      have hInnerAbs :
          |inner ℝ d (Matrix.toEuclideanLin B dHat)| ≤
            ‖d‖ * ‖Matrix.toEuclideanLin B dHat‖ := by
        simpa [mul_comm] using abs_real_inner_le_norm d (Matrix.toEuclideanLin B dHat)
      have hBdHatNorm :
          ‖Matrix.toEuclideanLin B dHat‖ ≤ ‖B‖ * ‖dHat‖ := by
        simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (A := B) dHat
      have hInnerLower :
          -(‖d‖ * ‖Matrix.toEuclideanLin B dHat‖) ≤
            inner ℝ d (Matrix.toEuclideanLin B dHat) :=
        (abs_le.mp hInnerAbs).1
      have hprod :
          ‖d‖ * ‖Matrix.toEuclideanLin B dHat‖ ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by
        calc
          ‖d‖ * ‖Matrix.toEuclideanLin B dHat‖ ≤ ‖d‖ * (‖B‖ * ‖dHat‖) := by
            gcongr
          _ = ‖B‖ * ‖dHat‖ * ‖d‖ := by ring
      have hneg :
          -inner ℝ d (Matrix.toEuclideanLin B dHat) ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by
        linarith
      have hhalf :
          -(1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat) ≤
            (1 / 2 : ℝ) * (‖B‖ * ‖dHat‖ * ‖d‖) := by
        linarith
      have hhalf_le :
          (1 / 2 : ℝ) * (‖B‖ * ‖dHat‖ * ‖d‖) ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by
        have hnonneg : 0 ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by
          positivity
        linarith
      exact le_trans hhalf hhalf_le
    linarith
  have hcontract :
      2 * ‖B‖ * ‖dHat‖ * ‖d‖ ≤ 6 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
    -- The full-step remainder already arrives directly from the quarter-decrease helper.
    have hprod_nonneg : 0 ≤ ‖B‖ * ‖dHat‖ * ‖d‖ := by
      positivity
    linarith
  dsimp [lam, dHat, dBar, Bsym, symInput, symGrad, pgrad, t]
  rw [hcore]
  have habsorb :
      -inner ℝ pgrad dBar + 2 * ‖B‖ * ‖dHat‖ * ‖d‖ ≤
        -(inner ℝ pgrad dBar -
            (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat)) +
          7 * ‖B‖ * ‖dHat‖ * ‖d‖ := by
    linarith [hcontract]
  exact le_trans hpgrad habsorb

/-- Helper for Chapter13 Lemma 13.6.4: a pure scalar assembly step combining the core decrease,
sigma lower bound, multiplier lower bound, and absorbed operator-product error. -/
private lemma predictedReductionStageAssembly
    {coreLhs coreMain hatErr sigmaLhs sigmaRhs multiplierTail deltaTail etaTail : ℝ}
    (hCore : coreLhs ≤ coreMain + hatErr)
    (hSigma : sigmaLhs ≤ sigmaRhs)
    (hMultiplier : -deltaTail ≤ multiplierTail)
    (hHat : hatErr ≤ etaTail) :
    coreLhs + sigmaLhs ≤
      coreMain + multiplierTail + sigmaRhs + (deltaTail + etaTail) := by
  have hCoreSigma : coreLhs + sigmaLhs ≤ coreMain + hatErr + sigmaRhs := by
    exact add_le_add hCore hSigma
  have hHatSigma : coreMain + hatErr + sigmaRhs ≤ coreMain + etaTail + sigmaRhs := by
    simpa [add_assoc, add_left_comm, add_comm] using
      add_le_add_left (add_le_add_right hHat sigmaRhs) coreMain
  have hTail : coreMain + etaTail + sigmaRhs ≤
      coreMain + multiplierTail + sigmaRhs + (deltaTail + etaTail) := by
    linarith
  exact le_trans hCoreSigma (le_trans hHatSigma hTail)

/-- Helper for Chapter13 Lemma 13.6.4: the predicted-reduction tail rewrites to the scalar normal
form used to compare the assembled stage inequality with `Pred_k`. -/
private lemma predictedReductionLowerBoundNormalForm
    (g : Point)
    (B : HessianApproximation)
    (A : Jacobian)
    (c : ConstraintPoint)
    (lam lamTrial : Multiplier)
    (sigma delta : ℝ)
    (d : Point) :
    powellYuanPredictedReduction
        g
        B
        A
        c
        lam
        lamTrial
        sigma
        d
        (powellYuanHatDirection (P̄[A]) d) -
      (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
        delta * ‖d‖ * ‖c‖ =
      -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
          (1 / 2 : ℝ) *
            inner ℝ d (Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))) +
        inner ℝ
          (lamTrial - lam)
          (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
        (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
        delta * ‖d‖ * ‖c‖ := by
  -- Normalize the predicted-reduction core and the sigma denominator in one spelling world, then
  -- close the remaining scalar identity by ring arithmetic.
  rw [powellYuanPredictedReduction_eq, powellYuanSigmaUpdateDenominator_eq]
  ring

/-- Helper for Chapter13 Lemma 13.6.4: transport the assembled scalar normal-form inequality to
the theorem-facing `Pred_k` spelling without repeating the large rewrite inside the stage lemma. -/
private lemma predictedReductionStageLowerBoundOfNormalForm
    (lhs Predk : ℝ)
    (g : Point)
    (B : HessianApproximation)
    (A : Jacobian)
    (c : ConstraintPoint)
    (lam lamTrial : Multiplier)
    (sigma delta : ℝ)
    (d : Point)
    (hPred :
      Predk =
        powellYuanPredictedReduction
          g
          B
          A
          c
          lam
          lamTrial
          sigma
          d
          (powellYuanHatDirection (P̄[A]) d))
    (hAssembled :
      lhs ≤
        -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
            (1 / 2 : ℝ) *
              inner ℝ d (Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))) +
          inner ℝ
            (lamTrial - lam)
            (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
          (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
          delta * ‖d‖ * ‖c‖) :
    lhs ≤
      Predk -
        (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
        delta * ‖d‖ * ‖c‖ := by
  -- Replace the assembled scalar normal form with the theorem-facing `Pred_k` spelling in one
  -- named equality, then transport the inequality across that equality.
  have hRewrite :
      -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
          (1 / 2 : ℝ) *
            inner ℝ d (Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))) +
        inner ℝ
          (lamTrial - lam)
          (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
        (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
        delta * ‖d‖ * ‖c‖ =
      Predk -
        (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
        delta * ‖d‖ * ‖c‖ := by
    rw [hPred]
    symm
    exact
      predictedReductionLowerBoundNormalForm
        (g := g)
        (B := B)
        (A := A)
        (c := c)
        (lam := lam)
        (lamTrial := lamTrial)
        (sigma := sigma)
        (delta := delta)
        (d := d)
  exact hRewrite ▸ hAssembled

/-- Helper for Chapter13 Lemma 13.6.4: combining the explicit `δ₂` and `14 η` tails into a single
`(δ₂ + 14 η) ‖d_k‖ ‖c_k‖` term keeps the stage inequality in the theorem-facing normal form. -/
private lemma predictedReductionStageCombineTails
    (lhs : ℝ)
    (g : Point)
    (B : HessianApproximation)
    (A : Jacobian)
    (c : ConstraintPoint)
    (lam lamTrial : Multiplier)
    (sigma delta2 eta : ℝ)
    (d dHat : Point)
    (hAssembled :
      lhs ≤
        -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
            (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat)) +
          inner ℝ
            (lamTrial - lam)
            (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
          (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
          (delta2 * ‖d‖ * ‖c‖ + 14 * eta * ‖d‖ * ‖c‖)) :
    lhs ≤
      -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
          (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat)) +
        inner ℝ
          (lamTrial - lam)
          (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
        (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
        (delta2 + 14 * eta) * ‖d‖ * ‖c‖ := by
  have htail :
      delta2 * ‖d‖ * ‖c‖ + 14 * eta * ‖d‖ * ‖c‖ =
        (delta2 + 14 * eta) * ‖d‖ * ‖c‖ := by
    ring
  calc
    lhs ≤
        -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
            (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat)) +
          inner ℝ
            (lamTrial - lam)
            (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
          (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
          (delta2 * ‖d‖ * ‖c‖ + 14 * eta * ‖d‖ * ‖c‖) := hAssembled
    _ =
        -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
            (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat)) +
          inner ℝ
            (lamTrial - lam)
            (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
          (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
          (delta2 + 14 * eta) * ‖d‖ * ‖c‖ := by
            rw [htail]

/-- Helper for Chapter13 Lemma 13.6.4: once the named hat direction is identified with
`powellYuanHatDirection (P̄[A]) d`, the theorem-facing `Pred_k` normal-form transport applies
without re-running the large stage rewrite. -/
private lemma predictedReductionStageLowerBoundOfNamedHatNormalForm
    (lhs Predk : ℝ)
    (g : Point)
    (B : HessianApproximation)
    (A : Jacobian)
    (c : ConstraintPoint)
    (lam lamTrial : Multiplier)
    (sigma delta : ℝ)
    (d dHat : Point)
    (hdHat : dHat = powellYuanHatDirection (P̄[A]) d)
    (hPred :
      Predk =
        powellYuanPredictedReduction
          g
          B
          A
          c
          lam
          lamTrial
          sigma
          d
          (powellYuanHatDirection (P̄[A]) d))
    (hAssembled :
      lhs ≤
        -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
            (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin B dHat)) +
          inner ℝ
            (lamTrial - lam)
            (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
          (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
          delta * ‖d‖ * ‖c‖) :
    lhs ≤
      Predk -
        (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
        delta * ‖d‖ * ‖c‖ := by
  have hAssembled' :
      lhs ≤
        -((inner ℝ (g - Matrix.toEuclideanLin A lam) d) +
            (1 / 2 : ℝ) *
              inner ℝ d (Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d))) +
          inner ℝ
            (lamTrial - lam)
            (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) +
          (sigma / 2 : ℝ) * powellYuanSigmaUpdateDenominator c A d +
          delta * ‖d‖ * ‖c‖ := by
    simpa [hdHat] using hAssembled
  exact
    predictedReductionStageLowerBoundOfNormalForm
      (lhs := lhs)
      (Predk := Predk)
      (g := g)
      (B := B)
      (A := A)
      (c := c)
      (lam := lam)
      (lamTrial := lamTrial)
      (sigma := sigma)
      (delta := delta)
      (d := d)
      hPred
      hAssembled'

/-- Helper for Chapter13 Lemma 13.6.4: extract the residual decrease, residual norm control, and
midpoint norm estimate from the fixed-stage Step-2 solution data. -/
private lemma predictedReductionStageConstraintData
    (B : HessianApproximation)
    (g : Point)
    (A : Jacobian)
    (c : ConstraintPoint)
    (Δ ξ b2 : ℝ)
    (d : Point)
    (h_b2 : 0 ≤ b2)
    (hsol : IsCdtSolution B g A c Δ ξ d)
    (hSection13325 : powellYuanSection13325 c A Δ ξ b2)
    (hJacobianRank : Matrix.rank A = m) :
    min ‖c‖ (b2 * Δ / ‖A⁺‖) ≤ ‖c‖ - ‖cdtConstraintResidual c A d‖ ∧
      ‖cdtConstraintResidual c A d‖ ≤ ‖c‖ ∧
      ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤ ‖c‖ := by
  have hsol_data :
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) d :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ d).1 hsol
  have hfeas :
      ‖d‖ ≤ Δ ∧ ‖cdtConstraintResidual c A d‖ ≤ ξ :=
    (mem_cdtFeasibleSet_iff Δ ξ c A d).1 hsol_data.1
  have hDelta_nonneg : 0 ≤ Δ := by
    exact le_trans (norm_nonneg _) hfeas.1
  have hResidualDecrease :
      min ‖c‖ (b2 * Δ / ‖A⁺‖) ≤ ‖c‖ - ‖cdtConstraintResidual c A d‖ := by
    have hDecrease :=
      powellYuanConstraintResidualDecreaseLowerBound
        (c := c)
        (A := A)
        (d := d)
        (trustRegionRadius := Δ)
        (ξ := ξ)
        (b2 := b2)
        h_b2
        hDelta_nonneg
        hJacobianRank
        hSection13325
        hfeas.2
    simpa [ge_iff_le] using hDecrease
  have hResidualNormLe :
      ‖cdtConstraintResidual c A d‖ ≤ ‖c‖ := by
    have hmin_nonneg : 0 ≤ min ‖c‖ (b2 * Δ / ‖A⁺‖) := by
      refine le_min (norm_nonneg _) ?_
      exact div_nonneg (mul_nonneg h_b2 hDelta_nonneg) (norm_nonneg _)
    exact sub_nonneg.mp (le_trans hmin_nonneg hResidualDecrease)
  have hMidpointNorm :
      ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤ ‖c‖ := by
    simpa using midpointConstraintResidualNorm_le (c := c) (A := A) (d := d) hResidualNormLe
  exact ⟨hResidualDecrease, hResidualNormLe, hMidpointNorm⟩

/-- Helper for Chapter13 Lemma 13.6.4: the multiplier-variation estimate and midpoint norm control
bound the product of the two norms that appears in the multiplier pairing term. -/
private lemma stageMultiplierMidpointProductBound
    (lam lamTrial : Multiplier)
    (A : Jacobian)
    (c : ConstraintPoint)
    (d : Point)
    (delta2 : ℝ)
    (hLamVariation : ‖lamTrial - lam‖ ≤ delta2 * ‖d‖)
    (hMidpointNorm :
      ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤ ‖c‖) :
    ‖lamTrial - lam‖ *
        ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤
      delta2 * ‖d‖ * ‖c‖ := by
  let midpoint := c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d
  have hdelta2d_nonneg : 0 ≤ delta2 * ‖d‖ := by
    exact le_trans (norm_nonneg _) hLamVariation
  have hmidpoint_nonneg : 0 ≤ ‖midpoint‖ := by
    exact norm_nonneg _
  have hProdRaw :
      ‖lamTrial - lam‖ * ‖midpoint‖ ≤ (delta2 * ‖d‖) * ‖c‖ := by
    exact mul_le_mul hLamVariation (by simpa [midpoint] using hMidpointNorm) hmidpoint_nonneg hdelta2d_nonneg
  simpa [midpoint, mul_assoc] using hProdRaw

/-- Helper for Chapter13 Lemma 13.6.4: the multiplier-variation estimate and midpoint norm control
imply the stagewise lower bound for the multiplier pairing term. -/
private lemma predictedReductionStageMultiplierLower
    (lam lamTrial : Multiplier)
    (A : Jacobian)
    (c : ConstraintPoint)
    (d : Point)
    (delta2 : ℝ)
    (hLamVariation : ‖lamTrial - lam‖ ≤ delta2 * ‖d‖)
    (hMidpointNorm :
      ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤ ‖c‖) :
    -(delta2 * ‖d‖ * ‖c‖) ≤
      inner ℝ (lamTrial - lam) (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) := by
  let midpoint := c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d
  have hProd :
      ‖lamTrial - lam‖ * ‖midpoint‖ ≤ delta2 * ‖d‖ * ‖c‖ := by
    exact
      stageMultiplierMidpointProductBound
        (lam := lam)
        (lamTrial := lamTrial)
        (A := A)
        (c := c)
        (d := d)
        (delta2 := delta2)
        hLamVariation
        hMidpointNorm
  -- Apply the real Cauchy-Schwarz bound to the negated first factor to get a lower bound.
  have hInnerLower :
      -(‖lamTrial - lam‖ * ‖midpoint‖) ≤ inner ℝ (lamTrial - lam) midpoint := by
    exact neg_le_of_abs_le (abs_real_inner_le_norm (lamTrial - lam) midpoint)
  have hNegProd :
      -(delta2 * ‖d‖ * ‖c‖) ≤
        -(‖lamTrial - lam‖ * ‖midpoint‖) := by
    simpa using neg_le_neg hProd
  simpa [midpoint] using le_trans hNegProd hInnerLower

/-- Helper for Chapter13 Lemma 13.6.4: the hat-direction norm estimate and uniform product bound
absorb the operator-product error into the final `14 η ‖d_k‖ ‖c_k‖` term. -/
private lemma predictedReductionStageHatDirectionAbsorb
    (B : HessianApproximation)
    (A : Jacobian)
    (c : ConstraintPoint)
    (d : Point)
    (eta : ℝ)
    (hResidualNormLe : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖)
    (hEtaStage : ‖A⁺‖ * ‖B‖ ≤ eta) :
    let dHat := powellYuanHatDirection (P̄[A]) d
    7 * ‖B‖ * ‖dHat‖ * ‖d‖ ≤ 14 * eta * ‖d‖ * ‖c‖ := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  have hHatNorm : ‖dHat‖ ≤ 2 * ‖A⁺‖ * ‖c‖ := by
    simpa [dHat] using
      hatDirection_norm_le_two_mul_pseudoinverse_mul_constraintNorm
        (A := A)
        (c := c)
        (d := d)
        hResidualNormLe
  have hEtaStage' : ‖B‖ * ‖A⁺‖ ≤ eta := by
    simpa [mul_comm] using hEtaStage
  have hEta_nonneg : 0 ≤ eta := by
    exact le_trans (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hEtaStage'
  have hTwo_nonneg : 0 ≤ (2 : ℝ) := by norm_num
  have hSeven_nonneg : 0 ≤ (7 : ℝ) := by norm_num
  have hOperatorHatCore : ‖B‖ * ‖dHat‖ ≤ 2 * eta * ‖c‖ := by
    have hScaledEta :
        2 * (‖B‖ * ‖A⁺‖) * ‖c‖ ≤ 2 * eta * ‖c‖ := by
      exact
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hEtaStage' hTwo_nonneg)
          (norm_nonneg _)
    calc
      ‖B‖ * ‖dHat‖ ≤ ‖B‖ * (2 * ‖A⁺‖ * ‖c‖) := by
        exact mul_le_mul_of_nonneg_left hHatNorm (norm_nonneg _)
      _ = 2 * (‖B‖ * ‖A⁺‖) * ‖c‖ := by ring
      _ ≤ 2 * eta * ‖c‖ := hScaledEta
  have hScaledOperator :
      7 * (‖B‖ * ‖dHat‖) * ‖d‖ ≤ 7 * (2 * eta * ‖c‖) * ‖d‖ := by
    exact
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hOperatorHatCore hSeven_nonneg)
        (norm_nonneg _)
  calc
    7 * ‖B‖ * ‖dHat‖ * ‖d‖ = 7 * (‖B‖ * ‖dHat‖) * ‖d‖ := by ring
    _ ≤ 7 * (2 * eta * ‖c‖) * ‖d‖ := hScaledOperator
    _ = 14 * eta * ‖d‖ * ‖c‖ := by ring

/-- Helper for Chapter13 Lemma 13.6.4: package the theorem-facing stagewise predicted-reduction
lower bound into one proposition so the supporting lemmas can reuse a single normal form. -/
private def predictedReductionStageBound
    (Pred : ℕ → ℝ)
    (sigma : ℕ → ℝ)
    (c : ℕ → ConstraintPoint)
    (jacobian : Point → Jacobian)
    (x d : ℕ → Point)
    (g : ℕ → Point)
    (B : ℕ → HessianApproximation)
    (Δ : ℕ → ℝ)
    (b2 delta1 : ℝ)
    (k : ℕ) : Prop :=
  (1 / 4 : ℝ) *
        ‖P̄ḡ[g k, B k, jacobian (x k), d k]‖ *
        min
          (Δ̄[Δ k, jacobian (x k), d k])
          (‖P̄ḡ[g k, B k, jacobian (x k), d k]‖ /
            (2 * ‖B k‖)) +
      (sigma k / 2 : ℝ) * ‖c k‖ * min ‖c k‖ ((b2 * Δ k) / ‖(jacobian (x k))⁺‖) ≤
    (Pred k -
      (sigma k / 2 : ℝ) *
        powellYuanSigmaUpdateDenominator
          (c k)
          (jacobian (x k))
          (d k) +
      delta1 * ‖d k‖ * ‖c k‖)

/-- Helper for Chapter13 Lemma 13.6.4: once the residual, midpoint, multiplier-variation, and
uniform product controls are fixed at stage `k`, the remaining lower bound is a pure scalar
assembly of the theorem-facing core, sigma, and tail terms. -/
private lemma predictedReductionStageFromLocalBounds
    (Pred : ℕ → ℝ)
    (sigma : ℕ → ℝ)
    (c : ℕ → ConstraintPoint)
    (jacobian : Point → Jacobian)
    (x d : ℕ → Point)
    (g : ℕ → Point)
    (lamTrial : ℕ → Multiplier)
    (B : ℕ → HessianApproximation)
    (Δ : ℕ → ℝ)
    (b2 delta2 eta : ℝ)
    (k : ℕ)
    (hk : 1 ≤ k)
    (ξk : ℝ)
    (h_sigma : ∀ k : ℕ, 1 ≤ k → 0 ≤ sigma k)
    (hsol : IsCdtSolution (B k) (g k) (jacobian (x k)) (c k) (Δ k) ξk (d k))
    (h_pred :
      ∀ k : ℕ, 1 ≤ k →
        Pred k =
          powellYuanPredictedReduction
            (g k)
            (B k)
            (jacobian (x k))
            (c k)
            (powellYuanStageMultiplier
              (g k)
              (B k)
              (jacobian (x k))
              (d k))
            (lamTrial k)
            (sigma k)
            (d k)
            (powellYuanHatDirection
              (P̄[jacobian (x k)])
              (d k)))
    (hdelta2 :
      ∀ k : ℕ,
        ‖powellYuanStageMultiplier
            (g k)
            (B k)
            (jacobian (x k))
            (d k) -
          lamTrial k‖ ≤
          delta2 * ‖d k‖)
    (heta : ∀ k : ℕ, ‖(jacobian (x k))⁺‖ * ‖B k‖ ≤ eta)
    (hResidualDecrease :
      min ‖c k‖ (b2 * Δ k / ‖(jacobian (x k))⁺‖) ≤
        ‖c k‖ - ‖cdtConstraintResidual (c k) (jacobian (x k)) (d k)‖)
    (hResidualNormLe :
      ‖cdtConstraintResidual (c k) (jacobian (x k)) (d k)‖ ≤ ‖c k‖)
    (hMidpointNorm :
      ‖c k + (1 / 2 : ℝ) • Matrix.toEuclideanLin (jacobian (x k)).transpose (d k)‖ ≤ ‖c k‖) :
    predictedReductionStageBound
      Pred
      sigma
      c
      jacobian
      x
      d
      g
      B
      Δ
      b2
      (delta2 + 14 * eta)
      k := by
  -- Freeze the stage multiplier and its normal component once so the later scalar bounds stay in a
  -- single spelling world.
  let lamk :=
    powellYuanStageMultiplier
      (g k)
      (B k)
      (jacobian (x k))
      (d k)
  let dHat := powellYuanHatDirection (P̄[jacobian (x k)]) (d k)
  let stageCore : ℝ :=
    (1 / 4 : ℝ) *
      ‖P̄ḡ[g k, B k, jacobian (x k), d k]‖ *
      min
        (Δ̄[Δ k, jacobian (x k), d k])
        (‖P̄ḡ[g k, B k, jacobian (x k), d k]‖ / (2 * ‖B k‖))
  let stageSigma : ℝ :=
    (sigma k / 2 : ℝ) * ‖c k‖ * min ‖c k‖ ((b2 * Δ k) / ‖(jacobian (x k))⁺‖)
  let stageLhs : ℝ := stageCore + stageSigma
  let stagePredictedCore : ℝ :=
    -((inner ℝ
          (g k - Matrix.toEuclideanLin (jacobian (x k)) lamk)
          (d k)) +
        (1 / 2 : ℝ) * inner ℝ (d k) (Matrix.toEuclideanLin (B k) dHat))
  let stageHatErr : ℝ := 7 * ‖B k‖ * ‖dHat‖ * ‖d k‖
  let stageMultiplierTail : ℝ :=
    inner ℝ
      (lamTrial k - lamk)
      (c k + (1 / 2 : ℝ) • Matrix.toEuclideanLin (jacobian (x k)).transpose (d k))
  let stageSigmaRhs : ℝ :=
    (sigma k / 2 : ℝ) * powellYuanSigmaUpdateDenominator (c k) (jacobian (x k)) (d k)
  let stageDeltaTail : ℝ := delta2 * ‖d k‖ * ‖c k‖
  let stageEtaTail : ℝ := 14 * eta * ‖d k‖ * ‖c k‖
  have hLamVariation : ‖lamTrial k - lamk‖ ≤ delta2 * ‖d k‖ := by
    simpa [lamk, norm_sub_rev] using hdelta2 k
  -- Orient the multiplier estimate to match the sign in the predicted-reduction normal form.
  have hMultiplierLower :
      -stageDeltaTail ≤ stageMultiplierTail := by
    simpa [stageDeltaTail, stageMultiplierTail] using
      predictedReductionStageMultiplierLower
        (lam := lamk)
        (lamTrial := lamTrial k)
        (A := jacobian (x k))
        (c := c k)
        (d := d k)
        (delta2 := delta2)
        hLamVariation
        hMidpointNorm
  have hSigmaLower :
      stageSigma ≤
        stageSigmaRhs := by
    dsimp [stageSigma, stageSigmaRhs]
    apply sigmaConstraintTerm_le_sigmaUpdateDenominator
      (σ := sigma k)
      (c := c k)
      (A := jacobian (x k))
      (d := d k)
      (t := min ‖c k‖ ((b2 * Δ k) / ‖(jacobian (x k))⁺‖))
    · exact h_sigma k hk
    · exact hResidualDecrease
    · exact hResidualNormLe
  -- Absorb the operator-product tail using the uniform `η` bound from the hypothesis.
  have hOperatorHatAbsorb :
      stageHatErr ≤ stageEtaTail := by
    simpa [stageHatErr, stageEtaTail] using
      predictedReductionStageHatDirectionAbsorb
        (B := B k)
        (A := jacobian (x k))
        (c := c k)
        (d := d k)
        (eta := eta)
        hResidualNormLe
        (heta k)
  have hCore :
      stageCore ≤
        stagePredictedCore + stageHatErr := by
    simpa [stageCore, stagePredictedCore, stageHatErr, lamk, dHat] using
      projectedPredictedReductionCore_le_negQuarter_add_hatError
        (B := B k)
        (g := g k)
        (A := jacobian (x k))
        (c := c k)
        (Δ := Δ k)
        (ξ := ξk)
        (d := d k)
        hsol
  -- Assemble the scalar core, sigma term, multiplier pairing, and absorbed operator-product tail.
  have hAssembled :
      stageLhs ≤
        stagePredictedCore + stageMultiplierTail + stageSigmaRhs + (stageDeltaTail + stageEtaTail) := by
    exact
      predictedReductionStageAssembly
        (coreLhs := stageCore)
        (coreMain := stagePredictedCore)
        (hatErr := stageHatErr)
        (sigmaLhs := stageSigma)
        (sigmaRhs := stageSigmaRhs)
        (multiplierTail := stageMultiplierTail)
        (deltaTail := stageDeltaTail)
        (etaTail := stageEtaTail)
        hCore
        hSigmaLower
        hMultiplierLower
        hOperatorHatAbsorb
  have hAssembledExpanded :
      stageLhs ≤
        -((inner ℝ (g k - Matrix.toEuclideanLin (jacobian (x k)) lamk) (d k)) +
            (1 / 2 : ℝ) * inner ℝ (d k) (Matrix.toEuclideanLin (B k) dHat)) +
          inner ℝ
            (lamTrial k - lamk)
            (c k + (1 / 2 : ℝ) • Matrix.toEuclideanLin (jacobian (x k)).transpose (d k)) +
          (sigma k / 2 : ℝ) *
            powellYuanSigmaUpdateDenominator (c k) (jacobian (x k)) (d k) +
          (delta2 * ‖d k‖ * ‖c k‖ + 14 * eta * ‖d k‖ * ‖c k‖) := by
    simpa [stagePredictedCore, stageMultiplierTail, stageSigmaRhs, stageDeltaTail, stageEtaTail] using
      hAssembled
  have hAssembledPredicted :
      stageLhs ≤
        -((inner ℝ (g k - Matrix.toEuclideanLin (jacobian (x k)) lamk) (d k)) +
            (1 / 2 : ℝ) * inner ℝ (d k) (Matrix.toEuclideanLin (B k) dHat)) +
          inner ℝ
            (lamTrial k - lamk)
            (c k + (1 / 2 : ℝ) • Matrix.toEuclideanLin (jacobian (x k)).transpose (d k)) +
          (sigma k / 2 : ℝ) *
            powellYuanSigmaUpdateDenominator (c k) (jacobian (x k)) (d k) +
          (delta2 + 14 * eta) * ‖d k‖ * ‖c k‖ := by
    exact
      predictedReductionStageCombineTails
        (lhs := stageLhs)
        (g := g k)
        (B := B k)
        (A := jacobian (x k))
        (c := c k)
        (lam := lamk)
        (lamTrial := lamTrial k)
        (sigma := sigma k)
        (delta2 := delta2)
        (eta := eta)
        (d := d k)
        (dHat := dHat)
        hAssembledExpanded
  exact
    predictedReductionStageLowerBoundOfNamedHatNormalForm
      (lhs := stageLhs)
      (Predk := Pred k)
      (g := g k)
      (B := B k)
      (A := jacobian (x k))
      (c := c k)
      (lam := lamk)
      (lamTrial := lamTrial k)
      (sigma := sigma k)
      (delta := delta2 + 14 * eta)
      (d := d k)
      (dHat := dHat)
      rfl
      (hPred := h_pred k hk)
      hAssembledPredicted

/-- Helper for Chapter13 Lemma 13.6.4: once the explicit multiplier-variation constant `δ₂`
and uniform product constant `η` are fixed, the stagewise predicted-reduction lower bound follows
with `δ₁ = δ₂ + 14 η`. -/
private lemma predictedReductionLowerBoundStageFromExplicitBounds
    (Pred : ℕ → ℝ)
    (sigma : ℕ → ℝ)
    (c : ℕ → ConstraintPoint)
    (jacobian : Point → Jacobian)
    (x d : ℕ → Point)
    (g : ℕ → Point)
    (lamTrial : ℕ → Multiplier)
    (B : ℕ → HessianApproximation)
    (Δ : ℕ → ℝ)
    (b2 delta2 eta : ℝ)
    (k : ℕ)
    (hk : 1 ≤ k)
    (ξk : ℝ)
    (h1362 : PowellYuanAssumption1362 x d jacobian B)
    (h_b2 : 0 ≤ b2)
    (h_sigma : ∀ k : ℕ, 1 ≤ k → 0 ≤ sigma k)
    (hsol : IsCdtSolution (B k) (g k) (jacobian (x k)) (c k) (Δ k) ξk (d k))
    (hSection13325 : powellYuanSection13325 (c k) (jacobian (x k)) (Δ k) ξk b2)
    (h_pred :
      ∀ k : ℕ, 1 ≤ k →
        Pred k =
          powellYuanPredictedReduction
            (g k)
            (B k)
            (jacobian (x k))
            (c k)
            (powellYuanStageMultiplier
              (g k)
              (B k)
              (jacobian (x k))
              (d k))
            (lamTrial k)
            (sigma k)
            (d k)
            (powellYuanHatDirection
              (P̄[jacobian (x k)])
              (d k)))
    (hdelta2 :
      ∀ k : ℕ,
        ‖powellYuanStageMultiplier
            (g k)
            (B k)
            (jacobian (x k))
            (d k) -
          lamTrial k‖ ≤
          delta2 * ‖d k‖)
    (heta : ∀ k : ℕ, ‖(jacobian (x k))⁺‖ * ‖B k‖ ≤ eta) :
    predictedReductionStageBound
      Pred
      sigma
      c
      jacobian
      x
      d
      g
      B
      Δ
      b2
      (delta2 + 14 * eta)
      k := by
  have hJacobianRank : Matrix.rank (jacobian (x k)) = m := by
    exact h1362.jacobian_fullColumnRank (x k) (h1362.iterate_mem_omega k hk)
  obtain ⟨hResidualDecrease, hResidualNormLe, hMidpointNorm⟩ :=
    predictedReductionStageConstraintData
      (B := B k)
      (g := g k)
      (A := jacobian (x k))
      (c := c k)
      (Δ := Δ k)
      (ξ := ξk)
      (b2 := b2)
      (d := d k)
      h_b2
      hsol
      hSection13325
      hJacobianRank
  exact
    predictedReductionStageFromLocalBounds
      (Pred := Pred)
      (sigma := sigma)
      (c := c)
      (jacobian := jacobian)
      (x := x)
      (d := d)
      (g := g)
      (lamTrial := lamTrial)
      (B := B)
      (Δ := Δ)
      (b2 := b2)
      (delta2 := delta2)
      (eta := eta)
      (k := k)
      (hk := hk)
      (ξk := ξk)
      (h_sigma := h_sigma)
      hsol
      h_pred
      hdelta2
      heta
      hResidualDecrease
      hResidualNormLe
      hMidpointNorm

/-- Helper for Chapter13 Lemma 13.6.4: once the explicit multiplier-variation constant `δ₂`
and uniform product constant `η` are fixed, the stagewise predicted-reduction lower bound follows
with `δ₁ = δ₂ + 14 η`. -/
private lemma predictedReductionLowerBoundFromExplicitBounds
    (Pred : ℕ → ℝ)
    (sigma : ℕ → ℝ)
    (c : ℕ → ConstraintPoint)
    (jacobian : Point → Jacobian)
    (x d : ℕ → Point)
    (g : ℕ → Point)
    (lamTrial : ℕ → Multiplier)
    (B : ℕ → HessianApproximation)
    (Δ : ℕ → ℝ)
    (b2 delta2 eta : ℝ)
    (h1362 : PowellYuanAssumption1362 x d jacobian B)
    (h_b2 : 0 ≤ b2)
    (h_sigma : ∀ k : ℕ, 1 ≤ k → 0 ≤ sigma k)
    (h_residualDecreaseSource :
      ∀ k : ℕ, 1 ≤ k →
        ∃ ξk : ℝ,
          IsCdtSolution
            (B k)
            (g k)
            (jacobian (x k))
            (c k)
            (Δ k)
            ξk
            (d k) ∧
          powellYuanSection13325 (c k) (jacobian (x k)) (Δ k) ξk b2)
    (h_pred :
      ∀ k : ℕ, 1 ≤ k →
        Pred k =
          powellYuanPredictedReduction
            (g k)
            (B k)
            (jacobian (x k))
            (c k)
            (powellYuanStageMultiplier
              (g k)
              (B k)
              (jacobian (x k))
              (d k))
            (lamTrial k)
            (sigma k)
            (d k)
            (powellYuanHatDirection
              (P̄[jacobian (x k)])
              (d k)))
    (hdelta2_pos : 0 < delta2)
    (hdelta2 :
      ∀ k : ℕ,
        ‖powellYuanStageMultiplier
            (g k)
            (B k)
            (jacobian (x k))
            (d k) -
          lamTrial k‖ ≤
          delta2 * ‖d k‖)
    (heta : ∀ k : ℕ, ‖(jacobian (x k))⁺‖ * ‖B k‖ ≤ eta) :
    ∃ delta1 : ℝ, 0 < delta1 ∧
      ∀ k : ℕ, 1 ≤ k →
        predictedReductionStageBound
          Pred
          sigma
          c
          jacobian
          x
          d
          g
          B
          Δ
          b2
          delta1
          k := by
  have heta_nonneg : 0 ≤ eta := by
    have hzero := heta 0
    exact le_trans (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hzero
  refine ⟨delta2 + 14 * eta, ?_, ?_⟩
  · have hscaledEta_nonneg : 0 ≤ 14 * eta := by
      exact mul_nonneg (by norm_num) heta_nonneg
    exact add_pos_of_pos_of_nonneg hdelta2_pos hscaledEta_nonneg
  intro k hk
  rcases h_residualDecreaseSource k hk with ⟨ξk, hsol, hSection13325⟩
  exact
    predictedReductionLowerBoundStageFromExplicitBounds
      (Pred := Pred)
      (sigma := sigma)
      (c := c)
      (jacobian := jacobian)
      (x := x)
      (d := d)
      (g := g)
      (lamTrial := lamTrial)
      (B := B)
      (Δ := Δ)
      (b2 := b2)
      (delta2 := delta2)
      (eta := eta)
      (k := k)
      (hk := hk)
      (ξk := ξk)
      h1362
      h_b2
      h_sigma
      hsol
      hSection13325
      h_pred
      hdelta2
      heta

/-- Chapter13 Lemma 13.6.4: there exists a positive constant `δ₁` such that the source
predicted-reduction lower bound holds at every book index `k ≥ 1` for the stagewise source
quantity `Pred_k`, where `Pred_k` is linked to the explicit Powell-Yuan predicted reduction
`(13.6.7)` through the source current multiplier
`powellYuanStageMultiplier (g k) (B k) (jacobian (x k)) (d k) = λ_k` and the trial multiplier
sequence `λ(x_k + d_k)`, written using the source-facing projector owner
`powellYuanProjector`, under the Chapter13 Assumption 13.6.2 stage setup, the source
Section 13.3 branch hypothesis together with the Step-2 solution data that feed Lemma 13.6.3
for the residual-decrease constant `b₂`, and the uniform multiplier/product bounds used in the
proof of the lemma. -/
theorem powellYuanPredictedReductionLowerBound
    (Pred : ℕ → ℝ)
    (sigma : ℕ → ℝ)
    (c : ℕ → ConstraintPoint)
    (jacobian : Point → Jacobian)
    (x d : ℕ → Point)
    (g : ℕ → Point)
    (lamTrial : ℕ → Multiplier)
    (B : ℕ → HessianApproximation)
    (Δ : ℕ → ℝ)
    (b2 : ℝ)
    (h1362 : PowellYuanAssumption1362 x d jacobian B)
    (h_b2 : 0 ≤ b2)
    (h_sigma : ∀ k : ℕ, 1 ≤ k → 0 ≤ sigma k)
    (h_residualDecreaseSource :
      ∀ k : ℕ, 1 ≤ k →
        ∃ ξk : ℝ,
          IsCdtSolution
            (B k)
            (g k)
            (jacobian (x k))
            (c k)
            (Δ k)
            ξk
            (d k) ∧
          powellYuanSection13325 (c k) (jacobian (x k)) (Δ k) ξk b2)
    (h_pred :
      ∀ k : ℕ, 1 ≤ k →
        Pred k =
          powellYuanPredictedReduction
            (g k)
            (B k)
            (jacobian (x k))
            (c k)
            (powellYuanStageMultiplier
              (g k)
              (B k)
              (jacobian (x k))
              (d k))
            (lamTrial k)
            (sigma k)
            (d k)
            (powellYuanHatDirection
              (P̄[jacobian (x k)])
              (d k)))
    (h_multiplierVariation :
      powellYuanMultiplierVariationBound
        (fun k ↦
          powellYuanStageMultiplier
            (g k)
            (B k)
            (jacobian (x k))
            (d k))
        lamTrial
        d)
    (h_uniformProduct : powellYuanUniformProductBound (jacobian ∘ x) B) :
    ∃ delta1 : ℝ, 0 < delta1 ∧
      ∀ k : ℕ, 1 ≤ k →
        (1 / 4 : ℝ) *
              ‖P̄ḡ[g k, B k, jacobian (x k), d k]‖ *
              min
                (Δ̄[Δ k, jacobian (x k), d k])
                (‖P̄ḡ[g k, B k, jacobian (x k), d k]‖ /
                  (2 * ‖B k‖)) +
            (sigma k / 2 : ℝ) * ‖c k‖ * min ‖c k‖ ((b2 * Δ k) / ‖(jacobian (x k))⁺‖) ≤
          (Pred k -
            (sigma k / 2 : ℝ) *
              powellYuanSigmaUpdateDenominator
                (c k)
                (jacobian (x k))
                (d k) +
            delta1 * ‖d k‖ * ‖c k‖) := by
  rw [powellYuanMultiplierVariationBound_iff] at h_multiplierVariation
  rw [powellYuanUniformProductBound_iff] at h_uniformProduct
  rcases h_multiplierVariation with ⟨delta2, hdelta2_pos, hdelta2⟩
  rcases h_uniformProduct with ⟨eta, heta⟩
  exact
    predictedReductionLowerBoundFromExplicitBounds
      (Pred := Pred)
      (sigma := sigma)
      (c := c)
      (jacobian := jacobian)
      (x := x)
      (d := d)
      (g := g)
      (lamTrial := lamTrial)
      (B := B)
      (Δ := Δ)
      (b2 := b2)
      (delta2 := delta2)
      (eta := eta)
      h1362
      h_b2
      h_sigma
      h_residualDecreaseSource
      h_pred
      hdelta2_pos
      hdelta2
      heta

namespace PowellYuanTrustRegionMethod

theorem normal_mem_range
    (A : Jacobian) (d : Point) :
    powellYuanHatDirection (P̄[A]) d ∈ A.toEuclideanLin.range :=
  hatDirection_mem_range A d

theorem tangent_mem_perp
    (A : Jacobian) (u : Point) :
    Matrix.toEuclideanLin (P̄[A]) u ∈ A.toEuclideanLin.rangeᗮ :=
  projector_apply_mem_rangeOrthogonal A u

theorem inner_tangent
    (A : Jacobian) (u : Point) :
    inner ℝ u (Matrix.toEuclideanLin (P̄[A]) u) =
      ‖Matrix.toEuclideanLin (P̄[A]) u‖ ^ (2 : ℕ) :=
  input_inner_projectedDirection_eq_normSq A u

theorem transpose_zero_of_perp
    (A : Jacobian) {v : Point}
    (hv : v ∈ A.toEuclideanLin.rangeᗮ) :
    Matrix.toEuclideanLin A.transpose v = 0 :=
  orthogonalComplement_eq_zero_under_transpose A hv

theorem midpoint_le
    (c : ConstraintPoint) (A : Jacobian) (d : Point)
    (hres : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖) :
    ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤ ‖c‖ :=
  midpointConstraintResidualNorm_le c A d hres

theorem normal_le_residual
    (A : Jacobian) (c : ConstraintPoint) (d : Point)
    (hres : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖) :
    ‖powellYuanHatDirection (P̄[A]) d‖ ≤ 2 * ‖A⁺‖ * ‖c‖ :=
  hatDirection_norm_le_two_mul_pseudoinverse_mul_constraintNorm A c d hres

theorem tangent_le
    (A : Jacobian) (d : Point) :
    ‖Matrix.toEuclideanLin (P̄[A]) d‖ ≤ ‖d‖ :=
  projectedDirection_norm_le_stepNorm A d

theorem normal_le
    (A : Jacobian) (d : Point) :
    ‖powellYuanHatDirection (P̄[A]) d‖ ≤ ‖d‖ :=
  hatDirection_norm_le_stepNorm A d

end PowellYuanTrustRegionMethod

end
