/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_1_3
import SunYuanOptimizationTheoryMethods.Chapter05.SR1Update
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

-- Domain sampling for this file:
-- * primary domain: SR1 quasi-Newton runs on Euclidean quadratic objectives;
-- * sampled owner declarations in the minimal closure:
--   `GeneralQuasiNewtonMethod`,
--   `GeneralQuasiNewtonMethod.GeneratedThrough`,
--   `quadraticObjective`,
--   `sr1Update`;
-- * best owner abstraction: the primitive SR1 recursion belongs to the run owner
--   `GeneralQuasiNewtonMethod`, while positive definiteness of the quadratic Hessian `G`
--   belongs to the source theorem hypotheses rather than to the SR1 recursion data itself;
-- * primitive data kept here: zero tolerance, a symmetric initial inverse approximation,
--   a nonvanishing SR1 denominator, and the SR1 update law;
-- * derived API kept here: `IsSR1Run.stepSpec` and the quadratic terminal-matrix theorem.

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- An SR1 run is a general quasi-Newton run with zero stopping tolerance, a symmetric initial
inverse-Hessian approximation, and, at each nonterminal stage, the SR1 inverse-Hessian update
applied to the generated step/secant data `x (k + 1) - x k` and `g (k + 1) - g k` on the
Euclidean matrix model `A.matrix`. Symmetry of later generated inverse-Hessian approximations is
then derived from the symmetric start and the rank-one SR1 formula. -/
def GeneralQuasiNewtonMethod.IsSR1Run {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f) : Prop :=
  A.ε = 0 ∧
    A.matrix0.IsSymm ∧
    ∀ k : ℕ, A.ε < ‖A.g k‖ →
      dotProduct
          (sr1Residual (A.matrix k) (A.g (k + 1) - A.g k) (A (k + 1) - A k))
          (A.g (k + 1) - A.g k) ≠ 0 ∧
        A.matrix (k + 1) = sr1Update (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k)

/-- Unfolding `A.IsSR1Run` gives zero stopping tolerance, a symmetric initial inverse-Hessian
matrix, and the stagewise SR1 denominator/update conditions. -/
theorem GeneralQuasiNewtonMethod.IsSR1Run.iff
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f} :
    A.IsSR1Run ↔
      A.ε = 0 ∧
        A.matrix0.IsSymm ∧
        ∀ k : ℕ, A.ε < ‖A.g k‖ →
          dotProduct
              (sr1Residual (A.matrix k) (A.g (k + 1) - A.g k) (A (k + 1) - A k))
              (A.g (k + 1) - A.g k) ≠ 0 ∧
            A.matrix (k + 1) = sr1Update (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) :=
  Iff.rfl

/-- An SR1 run has zero stopping tolerance. -/
@[simp] theorem GeneralQuasiNewtonMethod.IsSR1Run.epsilon_eq_zero
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f} (hSR1 : A.IsSR1Run) :
    A.ε = 0 :=
  hSR1.1

/-- An SR1 run starts from a symmetric inverse-Hessian approximation. -/
theorem GeneralQuasiNewtonMethod.IsSR1Run.matrix0_isSymm
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f} (hSR1 : A.IsSR1Run) :
    A.matrix0.IsSymm :=
  hSR1.2.1

/-- At every nonterminal stage, an SR1 run has a nonzero SR1 denominator. -/
theorem GeneralQuasiNewtonMethod.IsSR1Run.denominator_ne_zero
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f}
    (hSR1 : A.IsSR1Run) (k : ℕ) (hNotStopped : A.ε < ‖A.g k‖) :
    dotProduct
        (sr1Residual (A.matrix k) (A.g (k + 1) - A.g k) (A (k + 1) - A k))
        (A.g (k + 1) - A.g k) ≠ 0 :=
  (hSR1.2.2 k hNotStopped).1

/-- At every nonterminal stage, an SR1 run applies the textbook SR1 matrix update. -/
theorem GeneralQuasiNewtonMethod.IsSR1Run.sr1_update
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f}
    (hSR1 : A.IsSR1Run) (k : ℕ) (hNotStopped : A.ε < ‖A.g k‖) :
    A.matrix (k + 1) = sr1Update (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) :=
  (hSR1.2.2 k hNotStopped).2

/-- Along the generated part of an SR1 run, symmetry is hereditary: every current inverse-
Hessian matrix `A.matrix k` is symmetric. This is the source-side invariant used in the
hereditary argument for Theorem 5.1.2. -/
theorem GeneralQuasiNewtonMethod.IsSR1Run.matrix_isSymm
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f}
    (hSR1 : A.IsSR1Run) {k : ℕ}
    (hGenerated : A.GeneratedThrough k) :
    (A.matrix k).IsSymm := by
  induction k with
  | zero =>
      change A.matrix0.IsSymm
      exact hSR1.matrix0_isSymm
  | succ j ih =>
      have hGeneratedPrev : A.GeneratedThrough j := by
        intro i hi
        exact hGenerated i (Nat.lt_trans hi (Nat.lt_succ_self j))
      have hNotStopped : A.ε < ‖A.g j‖ := hGenerated j (Nat.lt_succ_self j)
      have hMatrixSymm : (A.matrix j).IsSymm := ih hGeneratedPrev
      have hRankOneSymm :
          (Matrix.vecMulVec
            (sr1Residual (A.matrix j) (A.g (j + 1) - A.g j) (A (j + 1) - A j))
            (sr1Residual (A.matrix j) (A.g (j + 1) - A.g j) (A (j + 1) - A j))).IsSymm := by
        refine Matrix.IsSymm.ext ?_
        intro i l
        simp [Matrix.vecMulVec_apply, mul_comm]
      rw [hSR1.sr1_update j hNotStopped]
      simpa [sr1Update] using
        hMatrixSymm.add
          (hRankOneSymm.smul
            ((dotProduct
                (sr1Residual (A.matrix j) (A.g (j + 1) - A.g j) (A (j + 1) - A j))
                (A.g (j + 1) - A.g j))⁻¹))

/-- Along any generated SR1 prefix, the next inverse-Hessian approximation is symmetric. -/
theorem GeneralQuasiNewtonMethod.IsSR1Run.next_matrix_isSymm
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f}
    (hSR1 : A.IsSR1Run) {k : ℕ} (hGenerated : A.GeneratedThrough (k + 1)) :
    (A.matrix (k + 1)).IsSymm :=
  hSR1.matrix_isSymm hGenerated

/-- Every generated SR1 stage has a symmetric next inverse-Hessian matrix, a nonvanishing SR1
denominator, and the explicit SR1 inverse-Hessian update formula. -/
theorem GeneralQuasiNewtonMethod.IsSR1Run.stepSpec
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f}
    (hSR1 : A.IsSR1Run) {k : ℕ} (hGenerated : A.GeneratedThrough (k + 1)) :
    (A.matrix (k + 1)).IsSymm ∧
      dotProduct
          (sr1Residual (A.matrix k) (A.g (k + 1) - A.g k) (A (k + 1) - A k))
          (A.g (k + 1) - A.g k) ≠ 0 ∧
        A.matrix (k + 1) = sr1Update (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) :=
  let hNotStopped : A.ε < ‖A.g k‖ := hGenerated k (Nat.lt_succ_self k)
  ⟨hSR1.next_matrix_isSymm hGenerated, hSR1.denominator_ne_zero k hNotStopped,
    hSR1.sr1_update k hNotStopped⟩

/-- The predicate `IsSR1Run` is proof-irrelevant. -/
instance GeneralQuasiNewtonMethod.isSR1Run_subsingleton
    {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f} :
    Subsingleton A.IsSR1Run := inferInstance

variable {G : MatrixN} {b : Point} {c : ℝ}

/-- Helper for Chapter05 Theorem 5.1.2: pairing a matrix action against a second vector
transfers the matrix to the transpose. -/
theorem QuasiNewton.dotProduct_toEuclideanLin_eq_transpose
    (A : MatrixN) (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  -- Expand both pairings to the same finite sum over matrix entries.
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Helper for Chapter05 Theorem 5.1.2: symmetric matrix actions can be moved from one side of
the Euclidean pairing to the other without changing the value. -/
theorem dotProduct_toEuclideanLin_of_isSymm
    {A : MatrixN} (hA : A.IsSymm) (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A v) := by
  -- Rewrite the transpose action away once and keep the proof at the matrix-action layer.
  simpa [hA.eq] using QuasiNewton.dotProduct_toEuclideanLin_eq_transpose A u v

/-- Helper for Chapter05 Theorem 5.1.2: the quadratic secant equals the Hessian applied to the
corresponding step along the fixed quadratic objective. -/
theorem quadraticSecant_eq_hessianStep
    {G : MatrixN} {b : Point} {c : ℝ}
    (A : GeneralQuasiNewtonMethod (quadraticObjective G b c)) (hPosDef : G.PosDef) (k : ℕ) :
    broydenSecant A.g k = Matrix.toEuclideanLin G (broydenStep A k) := by
  have hGsymm : G.IsSymm := posDef_isSymm hPosDef
  have hgk1 : A.g (k + 1) = Matrix.toEuclideanLin G (A (k + 1)) + b := by
    -- Identify the recorded gradient at stage `k + 1` with the quadratic gradient formula.
    calc
      A.g (k + 1) = gradient (quadraticObjective G b c) (A (k + 1)) := by
        symm
        exact A.gradient_eq (k + 1)
      _ = Matrix.toEuclideanLin G (A (k + 1)) + b := by
        exact gradient_quadraticObjective G b c hGsymm (A (k + 1))
  have hgk : A.g k = Matrix.toEuclideanLin G (A k) + b := by
    -- The same quadratic gradient identification holds at stage `k`.
    calc
      A.g k = gradient (quadraticObjective G b c) (A k) := by
        symm
        exact A.gradient_eq k
      _ = Matrix.toEuclideanLin G (A k) + b := by
        exact gradient_quadraticObjective G b c hGsymm (A k)
  -- Identify both recorded gradients with the explicit quadratic gradient and subtract.
  calc
    broydenSecant A.g k
        = (Matrix.toEuclideanLin G (A (k + 1)) + b) - (Matrix.toEuclideanLin G (A k) + b) := by
            rw [broydenSecant, hgk1, hgk]
    _ = Matrix.toEuclideanLin G (A (k + 1) - A k) := by
          simp
    _ = Matrix.toEuclideanLin G (broydenStep A k) := by
          rfl

/-- Helper for Chapter05 Theorem 5.1.2: if the SR1 denominator is nonzero, then the raw SR1
update sends the secant vector `y` to the step `s`. -/
theorem sr1Update_toEuclideanLin_apply
    (H : MatrixN) (s y : Point) (hdenom : dotProduct (sr1Residual H y s) y ≠ 0) :
    Matrix.toEuclideanLin (sr1Update H s y) y = s := by
  let r := sr1Residual H y s
  have hcorr :
      Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y = r := by
    -- Evaluate the rank-one correction on the current secant before canceling the denominator.
    calc
      Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y
          = (dotProduct r y)⁻¹ • Matrix.toEuclideanLin (Matrix.vecMulVec r r) y := by
              simp
      _ = (dotProduct r y)⁻¹ • (dotProduct r y • r) := by
            rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
            simp [Matrix.vecMulVec_mulVec]
      _ = r := by
            simp [hdenom, r]
  -- Expand the update and rewrite the correction back to the residual `s - H y`.
  calc
    Matrix.toEuclideanLin (sr1Update H s y) y
        = Matrix.toEuclideanLin
            (H + (dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y := by
              simp [sr1Update, r]
    _ = Matrix.toEuclideanLin H y +
          Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y := by
          simp
    _ = Matrix.toEuclideanLin H y + r := by
          rw [hcorr]
    _ = s := by
          simp [r, sr1Residual, sub_eq_add_neg, add_left_comm]

/-- Helper for Chapter05 Theorem 5.1.2: an SR1 correction acts trivially on any vector
orthogonal to the current residual. -/
theorem sr1Update_apply_of_residual_orthogonal
    (H : MatrixN) (s y z : Point)
    (horth : dotProduct (sr1Residual H y s) z = 0) :
    Matrix.toEuclideanLin (sr1Update H s y) z = Matrix.toEuclideanLin H z := by
  let r := sr1Residual H y s
  -- Evaluate the SR1 rank-one correction on `z`; the orthogonality hypothesis kills it.
  calc
    Matrix.toEuclideanLin (sr1Update H s y) z
        = Matrix.toEuclideanLin H z +
            Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) z := by
              simp [sr1Update, r]
    _ = Matrix.toEuclideanLin H z +
          (dotProduct r y)⁻¹ • Matrix.toEuclideanLin (Matrix.vecMulVec r r) z := by
          simp
    _ = Matrix.toEuclideanLin H z +
          (dotProduct r y)⁻¹ • (dotProduct r z • r) := by
          congr 1
          ext i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
    _ = Matrix.toEuclideanLin H z := by
          simp [horth, r]

/-- Helper for Chapter05 Theorem 5.1.2: once a symmetric inverse approximation `H` is exact on
an earlier quadratic secant `G t`, the next SR1 residual is orthogonal to that already-fixed
secant. -/
theorem sr1Residual_dotProduct_eq_zero_of_exact
    {G : MatrixN} (hG : G.IsSymm) {H : MatrixN} (hH : H.IsSymm) {s t : Point}
    (hexact : Matrix.toEuclideanLin H (Matrix.toEuclideanLin G t) = t) :
    dotProduct (sr1Residual H (Matrix.toEuclideanLin G s) s)
      (Matrix.toEuclideanLin G t) = 0 := by
  have hHswap :
      dotProduct (Matrix.toEuclideanLin H (Matrix.toEuclideanLin G s))
        (Matrix.toEuclideanLin G t) =
        dotProduct (Matrix.toEuclideanLin G s)
          (Matrix.toEuclideanLin H (Matrix.toEuclideanLin G t)) := by
    simpa using
      dotProduct_toEuclideanLin_of_isSymm hH
        (Matrix.toEuclideanLin G s) (Matrix.toEuclideanLin G t)
  have hGswap :
      dotProduct (Matrix.toEuclideanLin G s) t =
        dotProduct s (Matrix.toEuclideanLin G t) := by
    simpa using dotProduct_toEuclideanLin_of_isSymm hG s t
  -- Move the symmetric matrix actions across the pairing so the two terms cancel exactly.
  calc
    dotProduct (sr1Residual H (Matrix.toEuclideanLin G s) s) (Matrix.toEuclideanLin G t)
        = dotProduct s (Matrix.toEuclideanLin G t) -
            dotProduct (Matrix.toEuclideanLin H (Matrix.toEuclideanLin G s))
              (Matrix.toEuclideanLin G t) := by
              simp [sr1Residual]
    _ = dotProduct s (Matrix.toEuclideanLin G t) -
          dotProduct (Matrix.toEuclideanLin G s)
            (Matrix.toEuclideanLin H (Matrix.toEuclideanLin G t)) := by
          rw [hHswap]
    _ = dotProduct s (Matrix.toEuclideanLin G t) -
          dotProduct (Matrix.toEuclideanLin G s) t := by
          rw [hexact]
    _ = dotProduct s (Matrix.toEuclideanLin G t) -
          dotProduct s (Matrix.toEuclideanLin G t) := by
          rw [hGswap]
    _ = 0 := by
          simp

/-- Helper for Chapter05 Theorem 5.1.2: every generated SR1 prefix is exact on all earlier
quadratic secants. -/
theorem sr1ExactOnPrefix
    {G : MatrixN} {b : Point} {c : ℝ}
    (A : GeneralQuasiNewtonMethod (quadraticObjective G b c))
    (hSR1 : A.IsSR1Run) (hPosDef : G.PosDef)
    (hGenerated : A.GeneratedThrough n) :
    ∀ m : ℕ, m ≤ n → ∀ j : Fin m,
      Matrix.toEuclideanLin (A.matrix m) (broydenSecant A.g j) = broydenStep A j := by
  have hGsymm : G.IsSymm := posDef_isSymm hPosDef
  intro m hm
  induction m with
  | zero =>
      intro j
      exact Fin.elim0 j
  | succ m ih =>
      intro j
      by_cases hlast : (j : ℕ) = m
      · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
        subst j
        have hNotStopped : A.ε < ‖A.g m‖ :=
          hGenerated m (lt_of_lt_of_le (Nat.lt_succ_self m) hm)
        -- The fresh SR1 stage enforces the new inverse secant equation directly.
        calc
          Matrix.toEuclideanLin (A.matrix (m + 1)) (broydenSecant A.g m)
              =
                Matrix.toEuclideanLin
                  (sr1Update (A.matrix m) (broydenStep A m) (broydenSecant A.g m))
                  (broydenSecant A.g m) := by
                    simpa [broydenStep, broydenSecant] using
                      congrArg
                        (fun M : MatrixN ↦
                          Matrix.toEuclideanLin M (broydenSecant A.g m))
                        (hSR1.sr1_update m hNotStopped)
          _ = broydenStep A m := by
                exact
                  sr1Update_toEuclideanLin_apply
                    (A.matrix m) (broydenStep A m) (broydenSecant A.g m)
                    (hSR1.denominator_ne_zero m hNotStopped)
      · have hm_le : m ≤ n := Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self m)) hm
        have hjm : (j : ℕ) < m := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hlast
        let jPrev : Fin m := ⟨j, hjm⟩
        have hprefix :
            Matrix.toEuclideanLin (A.matrix m) (broydenSecant A.g j) = broydenStep A j := by
          simpa [jPrev] using ih hm_le jPrev
        have hGeneratedPrefix : A.GeneratedThrough m := by
          intro i hi
          exact hGenerated i (lt_of_lt_of_le hi hm_le)
        have hMatrixSymm : (A.matrix m).IsSymm := hSR1.matrix_isSymm hGeneratedPrefix
        have hNotStopped : A.ε < ‖A.g m‖ :=
          hGenerated m (lt_of_lt_of_le (Nat.lt_succ_self m) hm)
        let gPoint : ℕ → Point := fun i ↦ A.g i
        let secant : ℕ → Point := fun i ↦ gPoint (i + 1) - gPoint i
        have horthPoint :
            dotProduct
              (sr1Residual (A.matrix m)
                (Matrix.toEuclideanLin G (broydenStep A m))
                (broydenStep A m))
              (Matrix.toEuclideanLin G (broydenStep A j)) = 0 := by
          -- Convert the already proved prefix exactness to the quadratic `G s` formulation.
          exact
            @sr1Residual_dotProduct_eq_zero_of_exact n G hGsymm
              (A.matrix m) hMatrixSymm (broydenStep A m) (broydenStep A j)
              (by
                simpa [quadraticSecant_eq_hessianStep A hPosDef j] using hprefix)
        have horth :
            dotProduct
              (sr1Residual (A.matrix m) (secant m) (broydenStep A m))
              (secant j) = 0 := by
          simpa [quadraticSecant_eq_hessianStep A hPosDef m,
            quadraticSecant_eq_hessianStep A hPosDef j, gPoint, secant, broydenSecant]
            using horthPoint
        -- Residual orthogonality shows that the new rank-one correction preserves older secants.
        calc
          Matrix.toEuclideanLin (A.matrix (m + 1)) (secant j)
              =
                Matrix.toEuclideanLin
                  (sr1Update (A.matrix m) (broydenStep A m) (secant m))
                  (secant j) := by
                    simpa [broydenStep, broydenSecant, gPoint, secant] using
                      congrArg
                        (fun M : MatrixN ↦
                          Matrix.toEuclideanLin M (secant j))
                        (hSR1.sr1_update m hNotStopped)
          _ = Matrix.toEuclideanLin (A.matrix m) (secant j) := by
                exact
                  sr1Update_apply_of_residual_orthogonal
                    (A.matrix m) (broydenStep A m) (secant m) (secant j) horth
          _ = broydenStep A j := by
                simpa [gPoint, secant, broydenSecant] using hprefix

/-- Chapter05 Theorem 5.1.2: if `G` is the positive-definite Hessian of a quadratic objective,
`A` is an SR1 run for `quadraticObjective G b c` starting from a symmetric inverse-Hessian
approximation, the run is generated through stage `n`, and the generated step vectors
`broydenStep A k` for
`k = 0, ..., n - 1` are linearly independent, then the SR1 method terminates after `n + 1`
steps, formalized here as `A.matrix n = G⁻¹`. -/
theorem sr1TerminalMatrix_eq_inv_of_linearIndependent_steps
    {G : MatrixN} {b : Point} {c : ℝ}
    (A : GeneralQuasiNewtonMethod (quadraticObjective G b c))
    (hSR1 : A.IsSR1Run)
    (hPosDef : G.PosDef)
    (hGenerated : A.GeneratedThrough n)
    (hstep : LinearIndependent ℝ (fun k : Fin n ↦ broydenStep A k)) :
    A.matrix n = G⁻¹ := by
    have hExact :
        ∀ j : Fin n,
          Matrix.toEuclideanLin (A.matrix n) (broydenSecant A.g j) = broydenStep A j := by
      intro j
      exact sr1ExactOnPrefix A hSR1 hPosDef hGenerated n le_rfl j
    have hcard : Fintype.card (Fin n) = Module.finrank ℝ Point := by
      -- The ambient Euclidean space has dimension `n`.
      simp
    have hspan :
        Submodule.span ℝ (Set.range fun j : Fin n ↦ broydenStep A j) = ⊤ := by
      exact hstep.span_eq_top_of_card_eq_finrank' hcard
    let stepBasis : Module.Basis (Fin n) ℝ Point :=
      Module.Basis.mk hstep hspan.ge
    have hmul : A.matrix n * G = 1 := by
      -- Compare `A.matrix n * G` with the identity on the step basis.
      apply Matrix.toEuclideanLin.injective
      exact stepBasis.ext fun j ↦ by
        have hExactStep :
            Matrix.toEuclideanLin (A.matrix n)
              (Matrix.toEuclideanLin G (broydenStep A j)) = broydenStep A j := by
            simpa [quadraticSecant_eq_hessianStep A hPosDef j] using hExact j
        simpa [stepBasis, Module.Basis.mk_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_mulVec] using hExactStep
    let _ := hPosDef.isUnit.invertible
    -- Cancel the positive-definite Hessian once at the matrix level to identify the terminal
    -- inverse approximation.
    calc
      A.matrix n = A.matrix n * 1 := by simp
      _ = A.matrix n * (G * G⁻¹) := by rw [Matrix.mul_inv_of_invertible]
      _ = (A.matrix n * G) * G⁻¹ := by rw [Matrix.mul_assoc]
      _ = 1 * G⁻¹ := by rw [hmul]
      _ = G⁻¹ := by simp
end
