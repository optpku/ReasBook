/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Minimax

universe u v

/-
Theorem 3.37 lies in the chapter's compact convex-concave minimax domain.

Sampled owner-style declarations:
- mathlib `Sion.exists_isSaddlePointOn`, the real-valued compact convex-concave saddle-point
  owner;
- mathlib `ContinuousOn.lowerSemicontinuousOn` and `ContinuousOn.upperSemicontinuousOn`, the
  canonical slice-semicontinuity bridges extracted from continuity on `P × S`;
- mathlib `ConvexOn.quasiconvexOn` and `ConcaveOn.quasiconcaveOn`, the standard bridges from the
  source convex/concave slice hypotheses to the Sion owner assumptions.
- mathlib `IsLeast.csInf_eq` and `IsGreatest.csSup_eq`, the canonical order-theoretic bridges from
  attained extrema to the source `sInf`/`sSup` expressions.

Best owner abstraction:
- source-facing: the minimax equality between the upper and lower slice-value expressions on `P`
  and `S`;
- core/canonical: `Sion.exists_isSaddlePointOn`;
- bridge/view: the slice semicontinuity and quasiconvexity/quasiconcavity consequences of the
  source continuity and convexity/concavity hypotheses, together with the `IsLeast`/`IsGreatest`
  extremum identifications of the two value images.

Primitive data:
- the compact nonempty primal set `P`;
- the compact nonempty dual set `S`;
- the payoff `Ψ`;
- continuity of `Ψ` on `P × S`;
- convexity of the `x`-slices and concavity of the `u`-slices.

Derived API:
- convexity of `P` and `S`, recovered from one primal slice and one dual slice because the slice
  owners `ConvexOn` and `ConcaveOn` already bundle convexity of the feasible set;
- the upper slice-value function `x ↦ sSup ((fun u ↦ Ψ x u) '' S)`;
- the lower slice-value function `u ↦ sInf ((fun x ↦ Ψ x u) '' P)`;
- the minimax equality below.

This refinement keeps the source-facing equality but replaces the local proof-level wheel with a
direct specialization of the canonical owner `Sion.exists_isSaddlePointOn`. The only extra work
is to derive the owner hypotheses already latent in the source data, then collapse the resulting
saddle point to the textbook `sInf`/`sSup` equality through the canonical attained-extremum
bridges `IsLeast.csInf_eq` and `IsGreatest.csSup_eq`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_37.lean
Theorem 3.37: for a continuous convex-concave payoff on compact nonempty sets `P` and `S`,
the infimum of the upper slice-value function `x ↦ sSup ((fun u ↦ Ψ x u) '' S)` over `P` equals
the supremum of the lower slice-value function `u ↦ sInf ((fun x ↦ Ψ x u) '' P)` over `S`.
-/
#check (_root_.Sion.minimax_of_continuousOn :
  ∀ {X : Type u} {U : Type v}
    [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
    {P : Set X} {S : Set U},
    P.Nonempty → S.Nonempty → IsCompact P → IsCompact S →
    ∀ {Ψ : X → U → ℝ},
    ContinuousOn (fun z : X × U ↦ Ψ z.1 z.2) (Set.prod P S) →
    (∀ u ∈ S, ConvexOn ℝ P (fun x ↦ Ψ x u)) →
    (∀ x ∈ P, ConcaveOn ℝ S (fun u ↦ Ψ x u)) →
    sInf ((fun x ↦ sSup ((fun u ↦ Ψ x u) '' S)) '' P) =
      sSup ((fun u ↦ sInf ((fun x ↦ Ψ x u) '' P)) '' S))
