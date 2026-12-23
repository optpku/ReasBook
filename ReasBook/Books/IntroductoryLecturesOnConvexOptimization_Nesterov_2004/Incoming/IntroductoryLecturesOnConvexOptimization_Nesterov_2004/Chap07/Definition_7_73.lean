/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.StaticProduction

open scoped BigOperators

universe u

/- Definition 7.73 lies in the chapter's attained-maximizer / geometric-mean-growth domain.

Related maximization results:
- mathlib `IsMaxOn`, the canonical owner for a chosen maximizer on a set;
- mathlib `isMaxOn_univ_iff`, the direct bridge from `IsMaxOn ... Set.univ` to the textbook
  pointwise domination formula;
- `BarrierSubgradientMethod.iterateGeometricMean_le_optimal` in `Chap07/Theorem_7_16`, the nearby
  Chapter 7 maximization theorem already phrased with the owner `IsMaxOn` on the feasible subtype;
- `Definition_3_26`, the chapter's recall-style pattern for source-facing optimization notions
  already owned by `IsMaxOn`.

Best owner abstraction:
- source-facing: an optimal static strategy over the feasible subtype `P`;
- core/canonical: `IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic`;
- bridge/view: `isMaxOn_univ_iff`, which expands this owner back to the pointwise inequality
  against every `y : P`.

Primitive data:
- the feasible subtype `P`;
- the horizon `N`;
- the positive period outputs `ψ`;
- a chosen feasible strategy `x : P`.

Derived API:
- the cumulative output `staticProductionTotalOutput ψ x`;
- the geometric-mean efficiency `staticProductionAverageEfficiency ψ x`;
- the optimality owner `IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic`;
- the textbook expansion of that owner through `isMaxOn_univ_iff`.

The previous version introduced a parallel structure
`OptimalStaticProductionStrategy` carrying a chosen feasible point together with the same
maximality condition that `IsMaxOn ... Set.univ` already owns on the subtype `P`. In this domain,
feasibility is already encoded by `xStatic : P`, so the wrapper added no mathematical content.
The shared static-production definitions give the production and efficiency objects, and
`IsMaxOn` expresses optimality directly on the feasible subtype.
-/

set_option linter.hashCommand false in
#check (@_root_.staticProductionTotalOutput : ∀ {X : Type u} {P : Set X} {N : ℕ},
  (Fin (N + 1) → P → {r : ℝ // 0 < r}) → P → ℝ)

set_option linter.hashCommand false in
#check (@_root_.staticProductionTotalOutput_def : ∀ {X : Type u} {P : Set X} {N : ℕ}
  (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r}) (x : P),
  _root_.staticProductionTotalOutput ψ x = ∏ k : Fin (N + 1), (ψ k x : ℝ))

set_option linter.hashCommand false in
#check (@_root_.staticProductionAverageEfficiency : ∀ {X : Type u} {P : Set X} {N : ℕ},
  (Fin (N + 1) → P → {r : ℝ // 0 < r}) → P → ℝ)

set_option linter.hashCommand false in
#check (@_root_.staticProductionAverageEfficiency_def : ∀ {X : Type u} {P : Set X} {N : ℕ}
  (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r}) (x : P),
  _root_.staticProductionAverageEfficiency ψ x =
    Real.rpow (_root_.staticProductionTotalOutput ψ x) ((1 : ℝ) / (N + 1 : ℝ)))

section OptimalStaticStrategy

variable {X : Type u} (P : Set X) (N : ℕ)
variable (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
variable (xStatic : P)

set_option linter.hashCommand false in
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_73.lean
Definition 7.73: an optimal static production strategy is a feasible point `xStatic : P` whose
cumulative output is maximal among all feasible static strategies. On the feasible subtype `P`,
this is exactly the canonical owner `IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic`,
and its average efficiency is the already-defined `staticProductionAverageEfficiency ψ xStatic`. -/
#check (_root_.isMaxOn_univ_iff :
  IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic ↔
    ∀ y : P, staticProductionTotalOutput ψ y ≤ staticProductionTotalOutput ψ xStatic)

end OptimalStaticStrategy
