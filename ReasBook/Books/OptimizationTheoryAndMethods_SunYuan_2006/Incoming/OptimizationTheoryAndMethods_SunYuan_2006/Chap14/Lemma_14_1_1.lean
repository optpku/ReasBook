/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_2
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative

open scoped Topology ClarkeDirectionalDerivative

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Lemma_14_1_1.lean
Chapter14 Lemma 14.1.1 (1): if `f` is Lipschitz near `x`, then its Clarke generalized
directional derivative `fᵒ(x; d)` is positively homogeneous in the direction variable. -/
#check (_root_.clarkeDirectionalDerivative_posHomogeneous :
  ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x)
    (d : E)
    (lam : ℝ)
    (h_lam : 0 ≤ lam),
    fᵒ(x; lam • d) = lam * fᵒ(x; d))

/- Chapter14 Lemma 14.1.1 (2): if `f` is Lipschitz near `x`, then its Clarke generalized
directional derivative `fᵒ(x; d)` is subadditive in the direction variable. -/
#check (_root_.clarkeDirectionalDerivative_subadditive :
  ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x)
    (d₁ d₂ : E),
    fᵒ(x; d₁ + d₂) ≤ fᵒ(x; d₁) + fᵒ(x; d₂))

/- Chapter14 Lemma 14.1.1 (3): if `f` is `K`-Lipschitz on some closed ball centered at `x`, then
the absolute value of the finite real-valued Clarke directional derivative is bounded by
`K * ‖d‖`. -/
#check (_root_.clarkeDirectionalDerivative_abs_le :
  ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (d : E)
    (K : NNReal)
    (h_lipschitz : ∃ ε : ℝ, 0 < ε ∧ LipschitzOnWith K f (Metric.closedBall x ε)),
    abs (clarkeDirectionalDerivReal f x d) ≤ (K : ℝ) * ‖d‖)

/- Chapter14 Lemma 14.1.1 (4): if `f` is Lipschitz near `x`, then the map sending `d` to the
finite real-valued Clarke directional derivative is Lipschitz. -/
#check (_root_.clarkeDirectionalDerivative_lipschitz :
  ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x),
    ∃ K : NNReal, LipschitzWith K (fun d ↦ clarkeDirectionalDerivReal f x d))

/- Chapter14 Lemma 14.1.1 (5): if `f` is Lipschitz near `x`, then `(y, e) ↦ fᵒ(y; e)` is upper
semicontinuous at `(x, d)` on `E × E`. -/
#check (_root_.clarkeDirectionalDerivative_upperSemicontinuousAt :
  ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x)
    (d : E),
    UpperSemicontinuousAt (fun p : E × E ↦ fᵒ(p.1; p.2)) (x, d))

/- Chapter14 Lemma 14.1.1 (6): if `f` is Lipschitz near `x`, then the Clarke generalized
directional derivative satisfies the sign-change identity
`fᵒ(x; -d) = (-f)ᵒ(x; d)`. -/
#check (_root_.clarkeDirectionalDerivative_neg_direction :
  ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x)
    (d : E),
    fᵒ(x; -d) = (-f)ᵒ(x; d))
