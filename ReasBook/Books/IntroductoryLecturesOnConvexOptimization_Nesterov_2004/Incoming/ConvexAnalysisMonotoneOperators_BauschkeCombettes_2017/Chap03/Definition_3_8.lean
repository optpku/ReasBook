/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

import Mathlib
import Incoming.ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_8
import ReasLib.Topology.MetricSpace.Projection

universe u

/- The textbook distance `d_C(x)` is formalized by the canonical metric-space
distance-to-a-set function `Metric.infDist x C`. -/
#check (_root_.Metric.infDist : ∀ {X : Type u} [PseudoMetricSpace X], X → Set X → ℝ)

/- The textbook set-valued projector onto `C` is written `P[C]`. -/
notation "P[" C "]" => setValuedProjector C

/- The textbook metric projection onto a Chebyshev set `C` is written `P[C, hC]`. -/
notation "P[" C ", " hC "]" => projectionPoint C hC

/- ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017:Chap03/Definition_3_8.lean -/
#check (_root_.setValuedProjector :
  ∀ {X : Type u} [PseudoMetricSpace X], Set X → SetValuedOperator X X)

#check (_root_.IsBestApproximation :
  ∀ {X : Type u} [PseudoMetricSpace X], X → Set X → X → Prop)

#check (_root_.mem_setValuedProjector_iff :
  ∀ {X : Type u} [PseudoMetricSpace X] {C : Set X} {x p : X},
    p ∈ setValuedProjector C x ↔ IsBestApproximation x C p)

#check (_root_.isBestApproximation_iff_mem_and_dist_eq_infDist :
  ∀ {X : Type u} [PseudoMetricSpace X] (x : X) (C : Set X) (p : X),
    IsBestApproximation x C p ↔ p ∈ C ∧ dist x p = Metric.infDist x C)

#check (_root_.IsProximinalIn :
  ∀ {X : Type u} [PseudoMetricSpace X], Set X → Prop)

#check (_root_.isProximinalIn_iff_forall_exists_bestApproximation :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X),
    IsProximinalIn C ↔ ∀ x : X, ∃ p : X, IsBestApproximation x C p)

#check (_root_.isProximinalIn_iff_forall_setValuedProjector_nonempty :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X),
    IsProximinalIn C ↔ ∀ x : X, (setValuedProjector C x).Nonempty)

#check (_root_.IsChebyshev :
  ∀ {X : Type u} [PseudoMetricSpace X], Set X → Prop)

#check (_root_.isChebyshev_iff_forall_existsUnique_bestApproximation :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X),
    IsChebyshev C ↔ ∀ x : X, ∃! p : X, IsBestApproximation x C p)

#check (_root_.isChebyshev_iff_forall_existsUnique_mem_setValuedProjector :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X),
    IsChebyshev C ↔ ∀ x : X, ∃! p : X, p ∈ setValuedProjector C x)

#check (_root_.projectionPoint :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X), IsChebyshev C → X → X)

#check (_root_.projectionPoint_mem_setValuedProjector :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X) (hC : IsChebyshev C) (x : X),
    projectionPoint C hC x ∈ setValuedProjector C x)

#check (_root_.projectionPoint_isBestApproximation :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X) (hC : IsChebyshev C) (x : X),
    IsBestApproximation x C (projectionPoint C hC x))

#check (_root_.projectionPoint_mem :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X) (hC : IsChebyshev C) (x : X),
    projectionPoint C hC x ∈ C)

#check (_root_.eq_projectionPoint_of_isBestApproximation :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X) (hC : IsChebyshev C) {x p : X},
    IsBestApproximation x C p → p = projectionPoint C hC x)

#check (_root_.setValuedProjector_eq_singleton_projectionPoint :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X) (hC : IsChebyshev C) (x : X),
    setValuedProjector C x = ({projectionPoint C hC x} : Set X))

#check (_root_.chebyshevProjector :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X), IsChebyshev C → X → C)

#check (_root_.chebyshevProjector_isBestApproximation :
  ∀ {X : Type u} [PseudoMetricSpace X] (C : Set X) (hC : IsChebyshev C) (x : X),
    IsBestApproximation x C (chebyshevProjector C hC x : X))
