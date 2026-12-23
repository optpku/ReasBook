/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Instances.EReal.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_1
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_3
import SunYuanOptimizationTheoryMethods.Chapter14.OneSidedDirectionalDeriv
import ReasLib.Optimization.Optimality.NonsmoothStationarity

open Filter
open scoped ClarkeDirectionalDerivative ClarkeDifferential

universe u

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Definition_14_1_extra_4.lean
Chapter14 Definition 14.1-extra-4 (1): the right directional derivative exists in every
direction and is nonnegative.
-/
#check (_root_.IsDirectionalStationaryPoint :
    ∀ (f : X → ℝ) (x : X), Prop)

#check (_root_.lowerDiniDirectionalDeriv :
    ∀ (f : X → ℝ) (x d : X), EReal)

#check (_root_.lowerDiniDirectionalDeriv_eq_liminf :
    ∀ (f : X → ℝ) (x d : X), lowerDiniDirectionalDeriv f x d =
    Filter.liminf
    (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal))
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)))

#check (_root_.isDirectionalStationaryPoint_iff :
    ∀ {f : X → ℝ} {x : X}, IsDirectionalStationaryPoint f x ↔
    (∀ d : X, HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d) ∧
    ∀ d : X, 0 ≤ oneSidedDirectionalDeriv f x d)

#check (_root_.isDirectionalStationaryPoint_iff_within_univ :
    ∀ {f : X → ℝ} {x : X}, IsDirectionalStationaryPoint f x ↔
    DirectionallyDifferentiableWithinAt Set.univ f ⟨x, by simp⟩ ∧
    ∀ d : X, 0 ≤ directionalDerivWithin Set.univ f ⟨x, by simp⟩ d)

#check (_root_.IsDirectionalStationaryPoint.hasOneSidedDirectionalDerivAt :
    ∀ {f : X → ℝ} {x d : X} (h : IsDirectionalStationaryPoint f x), HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d)

#check (_root_.IsDirectionalStationaryPoint.directionallyDifferentiableWithinAt_univ :
    ∀ {f : X → ℝ} {x : X} (h : IsDirectionalStationaryPoint f x), DirectionallyDifferentiableWithinAt Set.univ f ⟨x, by simp⟩)

#check (_root_.IsDirectionalStationaryPoint.nonneg_oneSidedDirectionalDeriv :
    ∀ {f : X → ℝ} {x d : X} (h : IsDirectionalStationaryPoint f x), 0 ≤ oneSidedDirectionalDeriv f x d)

#check (_root_.IsDirectionalStationaryPoint.nonneg_directionalDerivWithin_univ :
    ∀ {f : X → ℝ} {x d : X} (h : IsDirectionalStationaryPoint f x), 0 ≤ directionalDerivWithin Set.univ f ⟨x, by simp⟩ d)

/- Chapter14 Definition 14.1-extra-4 (2): every lower Dini directional derivative is nonnegative.
-/
#check (_root_.IsDiniStationaryPoint :
    ∀ (f : X → ℝ) (x : X), Prop)

#check (_root_.isDiniStationaryPoint_iff :
    ∀ {f : X → ℝ} {x : X}, IsDiniStationaryPoint f x ↔ ∀ d : X, 0 ≤ lowerDiniDirectionalDeriv f x d)

#check (_root_.IsDiniStationaryPoint.nonneg_lowerDiniDirectionalDeriv :
    ∀ {f : X → ℝ} {x d : X} (h : IsDiniStationaryPoint f x), 0 ≤ lowerDiniDirectionalDeriv f x d)

/- Chapter14 Definition 14.1-extra-4 (3): every Clarke directional derivative is nonnegative.
-/
#check (_root_.IsClarkeStationaryPoint :
    ∀ (f : X → ℝ) (x : X), Prop)

#check (_root_.isClarkeStationaryPoint_iff :
    ∀ {f : X → ℝ} {x : X}, IsClarkeStationaryPoint f x ↔
    ∀ d : X, 0 ≤ fᵒ(x; d))

#check (_root_.IsClarkeStationaryPoint.nonneg_clarkeDirectionalDeriv :
    ∀ {f : X → ℝ} {x d : X} (h : IsClarkeStationaryPoint f x), 0 ≤ fᵒ(x; d))

/- Chapter14 Definition 14.1-extra-4 (4): Clarke stationarity is equivalent to zero belonging
to the Clarke differential.
-/
#check (_root_.isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential :
    ∀ {f : X → ℝ} {x : X}, IsClarkeStationaryPoint f x ↔
    (0 : StrongDual ℝ X) ∈ (∂ᶜ f) x)

#check (_root_.lowerDiniDirectionalDeriv_le_clarke_of_locallyLipschitzAt :
    ∀ {f : X → ℝ} {x d : X} (h_local : LocallyLipschitzAt f x), lowerDiniDirectionalDeriv f x d ≤ fᵒ(x; d))

/- Chapter14 Definition 14.1-extra-4 (5): a local minimizer is Dini stationary.
-/
#check (_root_.IsLocalMin.isDiniStationaryPoint :
    ∀ {f : X → ℝ} {x : X}
    (h_min : IsLocalMin f x), IsDiniStationaryPoint f x)

/- Chapter14 Definition 14.1-extra-4 (6): a local minimizer is directionally stationary
if its right directional derivative exists in every direction.
-/
#check (_root_.IsLocalMin.isDirectionalStationaryPoint :
    ∀ {f : X → ℝ} {x : X}
    (h_min : IsLocalMin f x)
    (h_dir : ∀ d : X, HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d), IsDirectionalStationaryPoint f x)

/- Chapter14 Definition 14.1-extra-4 (7): a Dini stationary point is Clarke stationary
if the function is locally Lipschitz there.
-/
#check (_root_.IsDiniStationaryPoint.isClarkeStationaryPoint :
    ∀ {f : X → ℝ} {x : X} (h : IsDiniStationaryPoint f x)
    (h_local : LocallyLipschitzAt f x), IsClarkeStationaryPoint f x)

#check (_root_.IsLocalMin.isClarkeStationaryPoint :
    ∀ {f : X → ℝ} {x : X}
    (h_min : IsLocalMin f x)
    (h_local : LocallyLipschitzAt f x), IsClarkeStationaryPoint f x)

#check (_root_.IsLocalMax.isClarkeStationaryPoint :
    ∀ {f : X → ℝ} {x : X}
    (h_max : IsLocalMax f x)
    (h_local : LocallyLipschitzAt f x), IsClarkeStationaryPoint f x)

#check (_root_.IsLocalExtr.isClarkeStationaryPoint :
    ∀ {f : X → ℝ} {x : X}
    (h_ext : IsLocalExtr f x)
    (h_local : LocallyLipschitzAt f x), IsClarkeStationaryPoint f x)

/- Chapter14 Definition 14.1-extra-4 (8): there is a Clarke stationary point that fails Dini stationarity.
-/
#check (_root_.exists_clarkeStationaryPoint_not_diniStationaryPoint :
    ∃ (f : ℝ → ℝ) (x : ℝ), IsClarkeStationaryPoint f x ∧ ¬ IsDiniStationaryPoint f x)

end
