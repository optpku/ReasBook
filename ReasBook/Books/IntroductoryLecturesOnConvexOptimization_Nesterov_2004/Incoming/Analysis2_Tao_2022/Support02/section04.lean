/-
Authors: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/Analysis2_Tao_2022/README.md (Contributors).
-/

import Mathlib
import Incoming.Analysis2_Tao_2022.Support01.section01_part1

import ReasLib.Topology.Connected.Metric
import ReasLib.Topology.Connected.Order
import ReasLib.Topology.Connected.Components

/- A metric space is disconnected if it admits disjoint nonempty open subsets whose union is the
whole space. -/
/- Defining equation: ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧
    V ∪ W = Set.univ -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.IsDisconnectedSpace : ∀ (X : Type*) [MetricSpace X], Prop)

/- Definition 2.7: [Connected and disconnected metric spaces] Let `(X, d)` be a metric space. We
say that `X` is disconnected iff there exist disjoint non-empty open sets `V` and `W` in `X` such
that `V ∪ W = X` (equivalently, `X` contains a non-empty proper subset that is both closed and
open). We say that `X` is connected iff it is non-empty and not disconnected; the empty set is
declared neither connected nor disconnected. -/
/- Defining equation: Nonempty X ∧ ¬ Metric.IsDisconnectedSpace X -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.IsConnectedSpace : ∀ (X : Type*) [MetricSpace X], Prop)

/- Definition 2.8: [Connected sets] Let `(X, d)` be a metric space and let `Y ⊆ X`. Equip `Y`
with the subspace metric. The subset `Y` is called connected if `(Y, d_Y)` is connected; it is
called disconnected if `(Y, d_Y)` is disconnected. -/
/- Defining equation: Metric.IsConnectedSpace (Subtype Y) -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.IsConnectedSubset : ∀ (X : Type*) [MetricSpace X] (Y : Set X), Prop)

/- A subset is disconnected when its subtype with the subspace metric is a disconnected metric
space. -/
/- Defining equation: Metric.IsDisconnectedSpace (Subtype Y) -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.IsDisconnectedSubset : ∀ (X : Type*) [MetricSpace X] (Y : Set X), Prop)

section
variable (Y : Type*) [MetricSpace Y]

/- Helper for Theorem 2.8: characterize disconnectedness via preconnectedness of the universe. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.exists_open_separation_iff_not_isPreconnected_univ Y : Metric.IsDisconnectedSpace Y ↔ ¬ IsPreconnected (Set.univ : Set Y))

end

/- Helper for Theorem 2.8: connectedness of a metric space via connectedness of the universal set. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isConnectedSpace_iff_isConnected_univ : ∀ (Y : Type*) [MetricSpace Y],
    Metric.IsConnectedSpace Y ↔ IsConnected (Set.univ : Set Y))

/- Helper for Theorem 2.8: connectedness of a subset of `Real` via `IsConnected` of the set. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isConnectedSubset_iff_isConnected Real : ∀ (X : Set Real),
    Metric.IsConnectedSubset Real X ↔ IsConnected X)

/- Helper for Theorem 2.8: on `Real`, connectedness of a nonempty set is equivalent to order-connectedness. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Real.isConnected_iff_ordConnected_of_nonempty : ∀ {X : Set Real} (hX : X.Nonempty),
    IsConnected X ↔ Set.OrdConnected X)

/- Helper for Theorem 2.8: the strict-interval property characterizes order-connectedness. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Set.forall_Icc_subset_of_lt_iff_ordConnected (α := Real) : ∀ (X : Set Real),
    ( (∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X) ↔
        Set.OrdConnected X ))

/- Theorem 2.8: Let `X` be a nonempty subset of the real line. Then the following statements are
equivalent: (a) `X` is connected; (b) whenever `x, y ∈ X` and `x < y`, the interval `[x, y]` is
contained in `X`; (c) `X` is an interval. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isConnectedSubset_real_tfae : ∀ (X : Set Real) (hX : X.Nonempty),
    List.TFAE
      [Metric.IsConnectedSubset Real X,
        ∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X,
        Set.OrdConnected X])

section
variable (X : Type*) [MetricSpace X]

/- Definition 2.9: Let `(X, d)` be a metric space and let `E ⊆ X`. The set `E` is path-connected
iff for every `x, y ∈ E` there exists a continuous function `γ : [0, 1] → E` with `γ(0) = x` and
`γ(1) = y`. -/
/- Defining equation: IsPathConnected E -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.IsPathConnected : Set X → Prop)

end

/- Helper for Theorem 2.9: `TaoIsConnectedSubset` is equivalent to `IsConnected`. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isConnectedSubset_iff_isConnected : ∀ (X : Type*) [MetricSpace X]
    (E : Set X),
    Metric.IsConnectedSubset X E ↔ IsConnected E)

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {f : X → Y} (hf : Continuous f) {E : Set X} (hE : IsConnected E)

/- Helper for Theorem 2.9: continuous images preserve connectedness of sets. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.IsConnected.image hE f hf.continuousOn : IsConnected (f '' E))

end

/- Theorem 2.9: [Continuity preserves connectedness] Let `f : X → Y` be continuous between metric
spaces. If `E` is a connected subset of `X`, then `f(E)` is a connected subset of `Y`. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isConnectedSubset_image : ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {E : Set X} (hE : Metric.IsConnectedSubset X E),
    Metric.IsConnectedSubset Y (f '' E))

/- Theorem 2.10: [Intermediate value theorem] Let `(X, d_X)` be a metric space, let `f : X → ℝ`
be continuous, and let `E ⊆ X` be connected. For any `a, b ∈ E` and any `y ∈ ℝ` satisfying either
`f(a) ≤ y ≤ f(b)` or `f(a) ≥ y ≥ f(b)`, there exists `c ∈ E` such that `f(c) = y`. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.intermediate_value_isConnectedSubset : ∀ {X : Type*} [MetricSpace X] {f : X → ℝ}
    (hf : Continuous f) {E : Set X} (hE : Metric.IsConnectedSubset X E) {a b : X} (ha : a ∈ E)
    (hb : b ∈ E) {y : ℝ} (hy : f a ≤ y ∧ y ≤ f b ∨ f b ≤ y ∧ y ≤ f a),
    ∃ c ∈ E, f c = y)

/- Helper for Theorem 2.11: in a discrete subspace, points within distance `< 1/2` coincide. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Subtype.eq_of_dist_lt_discrete_half : ∀ {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    {x y : Subtype E} (hxy : dist x y < (1 / 2 : ℝ)),
    x = y)

/- Helper for Theorem 2.11: singleton subsets of a discrete subspace are open. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.isOpen_singleton_subtype_of_discreteMetric : ∀ {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (x : Subtype E),
    IsOpen ({x} : Set (Subtype E)))

/- Theorem 2.11: in the discrete metric, any subset with at least two distinct points is
disconnected (for the subspace topology). -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isDisconnectedSubset_of_two_points_of_discreteMetric : ∀ {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (hE : ∃ x ∈ E, ∃ y ∈ E, x ≠ y),
    Metric.IsDisconnectedSubset X E)

/- Theorem 2.12: Let `(X, d)` be a connected metric space and let `(Y, d_disc)` be a metric space
equipped with the discrete metric `d_disc(y1,y2)=0` if `y1=y2` and `d_disc(y1,y2)=1` otherwise.
For a function `f : X → Y`, the following are equivalent: (1) `f` is continuous; (2) `f` is
constant. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.continuous_iff_constant_of_connected_discrete : ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : Metric.IsConnectedSpace X)
    (hdisc : ∀ y1 y2 : Y, dist y1 y2 = discreteMetric (X := Y) y1 y2) (f : X → Y),
    Continuous f ↔ ∀ x1 x2 : X, f x1 = f x2)

/- Proposition 2.20: every non-empty path-connected set in a metric space is connected. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isConnectedSubset_of_nonempty_pathConnected : ∀ {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnected E),
    Metric.IsConnectedSubset X E)

/- Theorem 2.13: Let `(X, d)` be a metric space and let `E ⊆ X` be nonempty. If `E` is
path-connected, then the closure `closure E` of `E` is connected. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isConnectedSubset_closure_of_pathConnected : ∀ {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnected E),
    Metric.IsConnectedSubset X (closure E))

/- Proposition 2.21: Let `(X, d)` be a metric space and let `E ⊆ X` be connected. Then the
closure `closure E` is connected. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.isConnectedSubset_closure : ∀ {X : Type*} [MetricSpace X] {E : Set X}
    (hE : Metric.IsConnectedSubset X E),
    Metric.IsConnectedSubset X (closure E))

/- Relation on a metric space given by membership in a common connected subset. -/
/- Defining equation: ∃ C : Set X, Metric.IsConnectedSubset X C ∧ x ∈ C ∧ y ∈ C -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.ConnectedInSubset : ∀ (X : Type*) [MetricSpace X] (x y : X), Prop)

/- The equivalence class of a point under `ConnectedInSubset`. -/
/- Defining equation: {y : X | Metric.ConnectedInSubset X x y} -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.connectedInSubsetClass : ∀ (X : Type*) [MetricSpace X] (x : X), Set X)

/- Helper for Proposition 2.22: `ConnectedInSubset` matches membership in the connected component. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.connectedInSubset_iff_mem_connectedComponent : ∀ {X : Type*} [MetricSpace X] {x y : X},
    Metric.ConnectedInSubset X x y ↔ y ∈ connectedComponent x)

/- Helper for Proposition 2.22: the equivalence class equals the connected component. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.connectedInSubsetClass_eq_connectedComponent : ∀ {X : Type*} [MetricSpace X] (x : X),
    Metric.connectedInSubsetClass X x = connectedComponent x)

/- Helper for Proposition 2.22: `ConnectedInSubset` is an equivalence relation. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.equivalence_connectedInSubset : ∀ {X : Type*} [MetricSpace X],
    Equivalence (Metric.ConnectedInSubset X))

/- Proposition 2.22: Let `(X, d)` be a metric space. Define `x ∼ y` iff there exists a connected
subset `C ⊆ X` with `x ∈ C` and `y ∈ C`. Then `∼` is an equivalence relation on `X`. Moreover, for
each `x ∈ X`, the equivalence class `[x] = {y ∈ X : y ∼ x}` is connected and closed in `X`. -/
/- Analysis2_Tao_2022:Chap02/section04.lean -/
#check (_root_.Metric.connectedInSubset_equivalence_and_class_connected_closed : ∀ (X : Type*) [MetricSpace X],
    Equivalence (Metric.ConnectedInSubset X) ∧
      ∀ x : X, Metric.IsConnectedSubset X (Metric.connectedInSubsetClass X x) ∧
        IsClosed (Metric.connectedInSubsetClass X x))
