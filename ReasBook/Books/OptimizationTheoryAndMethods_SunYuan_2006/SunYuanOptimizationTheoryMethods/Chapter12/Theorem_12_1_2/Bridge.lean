/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

section

variable {n m : ℕ}

/-- The concrete Step-2 Newton residual from `(12.1.18)` for Algorithm 12.1.1 at the fixed
problem `problem`: its upper block is the Lagrangian stationarity residual, while its lower
block is the canonical vector of linearized equality constraints
`i ↦ problem.constraintLinearization x δx i`. -/
def lagrangeNewtonDirectionEquation
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ) :
    ℕ →
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m →
          LagrangeNewtonPoint n →
            LagrangeNewtonMultiplier m →
              LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
  fun _ x lam δx δlam ↦
    let A := problem.constraintGradientMatrix x
    ( Matrix.toEuclideanLin (W x lam) δx
        - Matrix.toEuclideanLin A δlam
        + (gradient problem.objective x - Matrix.toEuclideanLin A lam)
    , WithLp.toLp 2 (fun i ↦ problem.constraintLinearization x δx i) )

/-- The lower block of `lagrangeNewtonDirectionEquation` is the canonical vector of
linearized equality constraints. -/
@[simp] theorem lagrangeNewtonDirectionEquation_constraint_apply
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m)
    (δx : LagrangeNewtonPoint n)
    (δlam : LagrangeNewtonMultiplier m)
    (i : Fin m) :
    (lagrangeNewtonDirectionEquation problem W k x lam δx δlam).2 i =
      problem.constraintLinearization x δx i :=
  rfl

/-- The Chapter 12 root residual at `(x, λ)`, namely the KKT residual
`(∇f(x) - A(x) λ, c(x))` whose vanishing encodes the source conclusion `P(x, λ) = 0`. -/
def lagrangeNewtonRootResidual
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
  let A := problem.constraintGradientMatrix x
  (gradient problem.objective x - Matrix.toEuclideanLin A lam, problem.constraintVector x)

/-- Unfolding `lagrangeNewtonRootResidual problem x lam` gives the concrete KKT residual
`(∇f(x) - A(x) λ, c(x))`. -/
theorem lagrangeNewtonRootResidual_eq
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    lagrangeNewtonRootResidual problem x lam =
      ( gradient problem.objective x
          - Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam
      , problem.constraintVector x ) := rfl

/-- `IsLagrangeNewtonRoot problem x lam` means that `(x, λ)` is a root of the Chapter 12
residual condition `P(x, λ) = 0`, encoded here by vanishing of the concrete KKT residual
`(∇f(x) - A(x) λ, c(x))`. -/
def IsLagrangeNewtonRoot
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) : Prop :=
  lagrangeNewtonRootResidual problem x lam = 0

/-- Unfolding `IsLagrangeNewtonRoot problem x lam` says that the Chapter 12 root condition is
exactly the vanishing of `lagrangeNewtonRootResidual problem x lam`. -/
theorem isLagrangeNewtonRoot_iff
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    IsLagrangeNewtonRoot problem x lam ↔
      lagrangeNewtonRootResidual problem x lam = 0 := Iff.rfl

/-- Helper for Chapter12 Theorem 12.1.2: the Chapter 12 merit function `P(x, λ)` attached to
the KKT residual, represented by the squared Euclidean/L2 norm of the full residual
`lagrangeNewtonRootResidual problem x lam`. The residual pair is first viewed in
`WithLp 2 (Point × Multiplier)` so this keeps the source merit surface from `(12.1.15)`-`(12.1.20)`,
not merely its zero set. -/
def lagrangeNewtonMeritFunction
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) : ℝ :=
  ‖WithLp.toLp 2 (lagrangeNewtonRootResidual problem x lam)‖ ^ (2 : ℕ)

/-- Helper for Chapter12 Theorem 12.1.2: unfolding
`lagrangeNewtonMeritFunction problem x lam` gives the squared-norm KKT-residual formula for the
source merit function `P(x, λ)`. -/
theorem lagrangeNewtonMeritFunction_eq
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    lagrangeNewtonMeritFunction problem x lam =
      ‖WithLp.toLp 2 (lagrangeNewtonRootResidual problem x lam)‖ ^ (2 : ℕ) := rfl

/-- Helper for Chapter12 Theorem 12.1.2: the Chapter 12 merit function vanishes exactly at the
roots of the KKT residual. -/
theorem lagrangeNewtonMeritFunction_eq_zero_iff
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    lagrangeNewtonMeritFunction problem x lam = 0 ↔ IsLagrangeNewtonRoot problem x lam := by
  -- The merit is the squared `ℓ²` norm of the KKT residual, so it vanishes exactly when the
  -- packaged residual vector is zero, hence when the underlying residual itself is zero.
  rw [lagrangeNewtonMeritFunction_eq, isLagrangeNewtonRoot_iff, pow_two]
  refine (mul_self_eq_zero.trans ?_)
  rw [norm_eq_zero]
  exact
    WithLp.toLp_eq_zero
      (p := (2 : ENNReal))
      (x := lagrangeNewtonRootResidual problem x lam)

namespace LagrangeNewtonMethod

/-- `method.IsFor problem W` records the theorem-local bridge saying that the canonical
Algorithm 12.1.1 owner `method` is being used for the fixed equality-constrained problem
`problem` with Hessian field `W`: its recorded Step-2 equation is the concrete Newton system
`(12.1.18)`, its recorded merit function is exactly the Chapter 12 KKT-residual merit function
`lagrangeNewtonMeritFunction problem`, and the stopping threshold is the exact source value
`0`. -/
def IsFor
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  method.directionEquation = lagrangeNewtonDirectionEquation problem W ∧
    method.meritFunction = lagrangeNewtonMeritFunction problem ∧
      method.tolerance = 0

/-- Under `method.IsFor problem W`, the recorded Step-2 equation is the concrete Newton
equation `(12.1.18)` for `problem`. -/
theorem IsFor.directionEquation_eq
    {method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)}
    {problem : EqualityConstrainedProblem n m}
    {W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ}
    (h : method.IsFor problem W) :
    method.directionEquation = lagrangeNewtonDirectionEquation problem W :=
  h.1

/-- Under `method.IsFor problem W`, the recorded merit function is exactly the fixed Chapter 12
merit function `lagrangeNewtonMeritFunction problem`. -/
theorem IsFor.meritFunction_eq
    {method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)}
    {problem : EqualityConstrainedProblem n m}
    {W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ}
    (h : method.IsFor problem W) :
    method.meritFunction = lagrangeNewtonMeritFunction problem :=
  h.2.1

/-- Under `method.IsFor problem W`, the recorded stopping tolerance is the exact source value
`0`. -/
theorem IsFor.tolerance_eq_zero
    {method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)}
    {problem : EqualityConstrainedProblem n m}
    {W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ}
    (h : method.IsFor problem W) :
    method.tolerance = 0 :=
  h.2.2

/-- Under `method.IsFor problem W`, the recorded merit-function root condition agrees with the
concrete Chapter 12 root residual because the recorded merit function is the fixed source
merit function `lagrangeNewtonMeritFunction problem`. -/
theorem IsFor.meritFunction_eq_zero_iff
    {method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)}
    {problem : EqualityConstrainedProblem n m}
    {W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ}
    (h : method.IsFor problem W)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    method.meritFunction x lam = 0 ↔ IsLagrangeNewtonRoot problem x lam := by
  -- Replace the recorded merit function by the fixed Chapter 12 merit function bridge.
  simpa [h.meritFunction_eq] using lagrangeNewtonMeritFunction_eq_zero_iff problem x lam

/-- `method.sourcePrimalDualIterate k` is the source-facing primal-dual sequence generated by
Algorithm 12.1.1: it agrees with the recorded pair `(x_k, λ_k)` until the first terminated
stage, and from the next stage onward it freezes at that first terminated pair instead of
reading arbitrary totalized post-termination bookkeeping. -/
noncomputable def sourcePrimalDualIterate
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (k : ℕ) : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m := by
  classical
  exact
    if h : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j then
      method.primalDualIterate (Nat.find h)
    else
      method.primalDualIterate k

/-- If no stage terminates, then the source-facing primal-dual sequence never freezes and agrees
with the recorded iterate pair at every index. -/
theorem sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (k : ℕ) :
    method.sourcePrimalDualIterate k = method.primalDualIterate k := by
  rw [sourcePrimalDualIterate]
  by_cases hPast : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j
  · rcases hPast with ⟨j, hj1, _, hjTerm⟩
    exact False.elim (hNoTermination j hj1 hjTerm)
  · simp [hPast]

/-- The stage-`k` KKT matrix `(12.1.12)` attached to `method` for the fixed problem `problem`
and Hessian field `W`, namely `[[W(x_k, λ_k), -A(x_k)], [-(A(x_k))ᵀ, 0]]`. -/
def kktMatrixAt
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  problem.lagrangeNewtonKKTMatrix
    (method.iterate k)
    (W (method.iterate k) (method.multiplier k))

/-- Unfolding `method.kktMatrixAt problem W k` gives the source KKT matrix `(12.1.12)` at
stage `k`. -/
theorem kktMatrixAt_eq
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) :
    method.kktMatrixAt problem W k =
      problem.lagrangeNewtonKKTMatrix
        (method.iterate k)
        (W (method.iterate k) (method.multiplier k)) :=
  rfl

/-- The source-facing stage-`k` KKT matrix `(12.1.12)` attached to `method` for the fixed
problem `problem` and Hessian field `W`, built from the genuine Algorithm 12.1.1 sequence
`method.sourcePrimalDualIterate k` that freezes after the first terminated stage. -/
def sourceKktMatrixAt
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  problem.lagrangeNewtonKKTMatrix
    (method.sourcePrimalDualIterate k).1
    (W (method.sourcePrimalDualIterate k).1 (method.sourcePrimalDualIterate k).2)

/-- Unfolding `method.sourceKktMatrixAt problem W k` gives the source KKT matrix `(12.1.12)`
along the genuine generated/frozen Algorithm 12.1.1 sequence. -/
theorem sourceKktMatrixAt_eq
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) :
    method.sourceKktMatrixAt problem W k =
      problem.lagrangeNewtonKKTMatrix
        (method.sourcePrimalDualIterate k).1
        (W (method.sourcePrimalDualIterate k).1 (method.sourcePrimalDualIterate k).2) :=
  rfl

/-- If no stage terminates, then the source-facing KKT matrix agrees with the raw stagewise KKT
matrix because `method.sourcePrimalDualIterate` agrees with `method.primalDualIterate`. -/
theorem sourceKktMatrixAt_eq_kktMatrixAt_of_no_termination
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (k : ℕ) :
    method.sourceKktMatrixAt problem W k = method.kktMatrixAt problem W k := by
  rw [sourceKktMatrixAt_eq, kktMatrixAt_eq,
    sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method hNoTermination k,
    _root_.LagrangeNewtonMethod.primalDualIterate_eq]

/-- `method.HasUniformlyBoundedKKTInverse problem W` means that along the stage indices
`k ≥ 1` of the Algorithm 12.1.1 sequence generated for the fixed problem `problem`, each source
KKT block matrix `[[W(x_k, λ_k), -A(x_k)], [-A(x_k)ᵀ, 0]]` from `(12.1.12)` built from the
explicit Hessian field `W` and the canonical Jacobian `A = problem.constraintGradientMatrix`
is invertible and its inverse has norm bounded by one common constant. -/
def HasUniformlyBoundedKKTInverse
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ bound : ℝ,
    0 ≤ bound ∧
      ∀ k : ℕ, 1 ≤ k →
        IsUnit (method.kktMatrixAt problem W k) ∧
          ‖(method.kktMatrixAt problem W k)⁻¹‖ ≤ bound

/-- `method.HasUniformlyBoundedSourceKKTInverse problem W` means that along the genuine
Algorithm 12.1.1 sequence `{(x_k, λ_k)}` generated by `method`, each source KKT block matrix
`[[W(x_k, λ_k), -A(x_k)], [-A(x_k)ᵀ, 0]]` from `(12.1.12)` built from the explicit Hessian field
`W` and the canonical Jacobian `A = problem.constraintGradientMatrix` is invertible and its
inverse has norm bounded by one common constant. After the first terminated stage this uses the
frozen source-facing sequence `method.sourcePrimalDualIterate`. -/
def HasUniformlyBoundedSourceKKTInverse
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ bound : ℝ,
    0 ≤ bound ∧
      ∀ k : ℕ, 1 ≤ k →
        IsUnit (method.sourceKktMatrixAt problem W k) ∧
          ‖(method.sourceKktMatrixAt problem W k)⁻¹‖ ≤ bound

/-- Unfolding `method.HasUniformlyBoundedKKTInverse problem W` gives a common norm bound for
the inverse KKT matrices `[[W(x_k, λ_k), -A(x_k)], [-A(x_k)ᵀ, 0]]⁻¹` along the stages `k ≥ 1`,
together with explicit invertibility of each stagewise KKT matrix. -/
theorem hasUniformlyBoundedKKTInverse_iff
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ) :
    method.HasUniformlyBoundedKKTInverse problem W ↔
      ∃ bound : ℝ,
        0 ≤ bound ∧
          ∀ k : ℕ, 1 ≤ k →
            IsUnit (method.kktMatrixAt problem W k) ∧
              ‖(method.kktMatrixAt problem W k)⁻¹‖ ≤ bound :=
  Iff.rfl

/-- Unfolding `method.HasUniformlyBoundedSourceKKTInverse problem W` gives a common norm bound
for the inverse KKT matrices `[[W(x_k, λ_k), -A(x_k)], [-A(x_k)ᵀ, 0]]⁻¹` along the genuine
generated/frozen Algorithm 12.1.1 sequence, together with explicit invertibility of each such
source-facing KKT matrix. -/
theorem hasUniformlyBoundedSourceKKTInverse_iff
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (problem : EqualityConstrainedProblem n m)
    (W :
      LagrangeNewtonPoint n →
        LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ) :
    method.HasUniformlyBoundedSourceKKTInverse problem W ↔
      ∃ bound : ℝ,
        0 ≤ bound ∧
          ∀ k : ℕ, 1 ≤ k →
            IsUnit (method.sourceKktMatrixAt problem W k) ∧
              ‖(method.sourceKktMatrixAt problem W k)⁻¹‖ ≤ bound :=
  Iff.rfl

end LagrangeNewtonMethod

end
