/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.LogSumExp

open scoped BigOperators

/- Proposition 3.21 lies in finite-family convex analysis.

Sampled owner-style declarations:
- mathlib `ConvexOn.map_sum_le`, the canonical finite operational convexity API;
- mathlib `convexOn_exp`, the canonical convexity owner for `Real.exp`;
- mathlib `strictConcaveOn_log_Ioi`, the canonical logarithm concavity API on positive reals.

Best owner abstraction:
- `ConvexOn` on a common domain, with the finite family carried by a `Finset` rather than by a
  concrete `Fin m` index model.

Primitive data:
- a set `s : Set E`;
- a finite index set `t : Finset ι`;
- a nonemptiness witness `ht : t.Nonempty`;
- a family `f : ι → E → ℝ`;
- convexity witnesses `hf : ∀ i ∈ t, ConvexOn ℝ s (f i)`.

Derived API:
- the finite log-sum-exp objective `x ↦ log (∑ i ∈ t, exp (f i x))`;
- `Fin m` and whole-space specializations obtained by taking `t = Finset.univ` and
  `s = Set.univ`.

Source/core/bridge triage:
- source-facing: Proposition 3.21 checks `convexOn_log_sum_exp_of_convexOn`, the theorem for finite
  log-sum-exp convexity on a common domain;
- bridge/view: downstream `Fin m` and `Set.univ` specializations.
-/

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_21.lean
Proposition 3.21. The log-sum-exp of a nonempty finite family of convex functions is convex
on their common domain.

Proof sketch: apply convexity of each `f i` to the convex combination of two points, then
exponentiate and sum the resulting inequalities. Hölder's inequality gives the key estimate
`∑ i, exp (f i (θ • x + (1 - θ) • y)) ≤ (∑ i, exp (f i x))^θ (∑ i, exp (f i y))^(1 - θ)`,
and taking `Real.log` yields the convexity inequality.
-/
#check (_root_.convexOn_log_sum_exp_of_convexOn :
  ∀ {ι : Type u} {E : Type v} [AddCommMonoid E] [Module ℝ E]
    (s : Set E) {t : Finset ι} {f : ι → E → ℝ},
    t.Nonempty → (∀ i ∈ t, ConvexOn ℝ s (f i)) →
    ConvexOn ℝ s (fun x ↦ Real.log (∑ i ∈ t, Real.exp (f i x))))
