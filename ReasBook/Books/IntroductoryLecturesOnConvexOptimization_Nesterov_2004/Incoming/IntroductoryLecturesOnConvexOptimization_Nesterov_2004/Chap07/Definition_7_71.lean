/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_3
import ReasLib.Optimization.DiagonalSemidefiniteRelaxation

open Matrix
open scoped BigOperators MatrixOrder RealSymmetricMatrixSpace

noncomputable section

/- Definition 7.71 lies in Chapter 7's symmetric-matrix / semidefinite-relaxation domain.

Sampled owner-style declarations:
- Chapter 5 `𝕊^n`, the project owner for real symmetric matrices;
- Chapter 5 `𝕊^n₊` and `mem_positiveSemidefiniteCone_iff`, the intrinsic positive-semidefinite
  cone inside `𝕊^n`;
- mathlib `Matrix.nonneg_iff_posSemidef`, the canonical bridge between matrix order and positive
  semidefiniteness;
- Chapter 1 `SetConstrainedMinimizationProblem.optimalValue`, a possible faithful `EReal` bridge
  for infima, but not the main owner here because Definition 7.71 itself is the source-facing
  real-valued quantity `ψ⋆`.

Best owner abstraction:
- source-facing: the feasible diagonal-majorant set and the real infimum `ψ⋆`;
- core/canonical: `𝕊^n`, `𝕊^n₊`, and `Matrix.diagonal`;
- bridge/view: the textbook order inequality `A ≤ D(y)` and the explicit `sInf` image formula.

Primitive data:
- `A : 𝕊^n`.

Derived API:
- feasibility expressed intrinsically by the diagonal slack matrix `D(y) - A ∈ 𝕊^n₊`;
- the companion order-form membership theorem below;
- the source-facing infimum of the coordinate-sum objective over the feasible set.

This refinement keeps Definition 7.71 source-facing, but removes the lower-level ambient-order
surface from the main feasible-set owner. The feasible set now grows from the chapter PSD-cone
owner `𝕊^n₊`, while the textbook matrix inequality survives as the companion bridge theorem.
The optimal value is also shortened to the canonical `Set.image` form on the ambient feasible set
instead of a `Set.range` over its subtype.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_71.lean
Definition 7.71: for a symmetric matrix `A ∈ ℝ^{n × n}`, the value `ψ⋆` is the infimum of
`⟨\bar e_n, y⟩ = ∑ i, y i` over all vectors `y ∈ ℝⁿ` whose diagonal matrix `D(y)` satisfies
`D(y) ⪰ A`. -/
#check (@_root_.DiagonalSemidefiniteRelaxation.optimalValue : ∀ {n : ℕ}, 𝕊^n → ℝ)

#check (@_root_.DiagonalSemidefiniteRelaxation.feasibleSet :
  ∀ {n : ℕ}, 𝕊^n → Set (EuclideanSpace ℝ (Fin n)))

#check (@_root_.DiagonalSemidefiniteRelaxation.mem_feasibleSet_iff :
  ∀ {n : ℕ} {A : 𝕊^n} {y : EuclideanSpace ℝ (Fin n)},
    y ∈ DiagonalSemidefiniteRelaxation.feasibleSet A ↔
      (A : Matrix (Fin n) (Fin n) ℝ) ≤ Matrix.diagonal (fun i : Fin n ↦ y i))

#check (@_root_.DiagonalSemidefiniteRelaxation.optimalValue_eq_sInf :
  ∀ {n : ℕ} (A : 𝕊^n),
    DiagonalSemidefiniteRelaxation.optimalValue A =
      sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, y i) ''
        DiagonalSemidefiniteRelaxation.feasibleSet A))

variable {n : ℕ}

/-- The feasible set of diagonal majorants `D(y) ⪰ A` for a symmetric real matrix `A`,
expressed intrinsically by requiring the slack matrix `D(y) - A` to lie in `𝕊^n₊`. -/
abbrev diagonalSemidefiniteRelaxationFeasibleSet
    (A : 𝕊^n) : Set (EuclideanSpace ℝ (Fin n)) :=
  DiagonalSemidefiniteRelaxation.feasibleSet A

-- Proof sketch: the diagonal matrix `D(y)` is canonically an element of `𝕊^n`, so the feasible
-- set is cut out by the PSD-cone condition `(D(y) - A) ∈ 𝕊^n₊`. Expanding membership in
-- `𝕊^n₊` and using `Matrix.nonneg_iff_posSemidef` identifies this with the textbook order
-- inequality `A ≤ D(y)`.
/-- Membership in the diagonal semidefinite relaxation feasible set means exactly that the
diagonal matrix `D(y)` majorizes `A` in the semidefinite order. -/
theorem mem_diagonalSemidefiniteRelaxationFeasibleSet_iff
    {A : 𝕊^n} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ diagonalSemidefiniteRelaxationFeasibleSet A ↔
      (A : Matrix (Fin n) (Fin n) ℝ) ≤ Matrix.diagonal (fun i : Fin n ↦ y i) :=
  DiagonalSemidefiniteRelaxation.mem_feasibleSet_iff

/-- The real infimum of the coordinate sum over the feasible diagonal majorants of `A`. -/
abbrev diagonalSemidefiniteRelaxationOptimalValue
    (A : 𝕊^n) : ℝ :=
  DiagonalSemidefiniteRelaxation.optimalValue A

-- Proof sketch: unfold `diagonalSemidefiniteRelaxationOptimalValue`; the right-hand side is
-- exactly the defining infimum of the linear objective over the feasible diagonal-majorant set.
/-- The diagonal semidefinite relaxation value is the infimum of the coordinate sum over all
feasible diagonal majorants. -/
theorem diagonalSemidefiniteRelaxationOptimalValue_eq_sInf
    (A : 𝕊^n) :
    diagonalSemidefiniteRelaxationOptimalValue A =
      sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, y i) ''
        diagonalSemidefiniteRelaxationFeasibleSet A) :=
  DiagonalSemidefiniteRelaxation.optimalValue_eq_sInf A

end
