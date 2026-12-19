/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.FirstOrderTaylorModel
import ReasLib.Analysis.Convex.QuadraticRemainder
import ReasLib.Analysis.Calculus.Gradient.QuadraticRemainder

open scoped Gradient Topology
open Asymptotics

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_5_9.lean
Proposition 1.5.9 is source-facing in first-order smooth optimization.

Source/core/bridge triage:
* source-facing: the converse implication from a global quadratic bound on the absolute affine
  first-order remainder with an explicit field `g` to the textbook Lipschitz conclusion
  `LipschitzWith L g`
* core/canonical: the explicit-data affine-model owner `affineModelAt f g x`
* bridge/view: under completeness, `HasGradientAt f (g x) x`, the identity `∇ f = g`, and the
  chapter owner pair `ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f)` from Definition 1.5.2

Primary domain:
* first-order smooth optimization on a real inner-product space, with complete-space companions
  only where the canonical gradient owner `∇ f` is used

Sampled owner-style declarations:
* `affineModelAt` in `FirstOrderTaylorModel`, the explicit-data affine approximation owner
* `ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f)` in `Definition_1_5_2`, the chapter owner for
  `C^{1,1}_L`
* `LipschitzWith L g` and `LipschitzWith.norm_sub_le`
* `HasGradientAt`
* `gradient_eq`

Owner abstraction:
* the explicit-data affine-model owner `affineModelAt f g x`
* under completeness, the canonical gradient specialization `firstOrderTaylorModelAt f x` and the
  Chapter 1 owner pair `ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f)`

Primitive data:
* a Lipschitz constant `L`
* a candidate gradient field `g : E → E`
* the global quadratic remainder estimate against the owner affine model `affineModelAt f g x`

Derived API:
* the source-facing smoothness statement `LipschitzWith L g`
* under completeness, the local gradient statement `HasGradientAt f (g x) x`
* under completeness, the identification `∇ f = g`
* under completeness, the canonical `C^{1,1}_L` owner statement
  `ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f)`

No extra wrapper is introduced here. The main proposition stays on the source-facing field `g`,
and the complete-space companions reuse the chapter owner directly instead of packaging a parallel
`... ∧ LipschitzWith L g` API. -/
#check (@_root_.ReasLib.Analysis.Convex.lipschitzWith_of_affineModel_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2),
    LipschitzWith L g)

/- gradient_secant_inner_bound_of_sub_affineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Convex.abs_inner_secant_le_of_affineModel_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y : E),
    |inner ℝ (g y - g x) (y - x)| ≤ (L : ℝ) * ‖y - x‖ ^ (2 : ℕ))

/- translated_endpoint_difference_linearization_error_bound -/
#check (@_root_.ReasLib.Analysis.Convex.translatedDifference_linearization_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y u : E) (t : ℝ),
    |(f (y + t • u) - f (x + t • u)) - (f y - f x) - t * inner ℝ (g y - g x) u| ≤
      (L : ℝ) * ‖t • u‖ ^ (2 : ℕ))

/- translated_endpoint_difference_hasDerivAt -/
#check (@_root_.ReasLib.Analysis.Convex.translatedDifference_hasDerivAt_zero :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y u : E),
    HasDerivAt
      (fun t : ℝ ↦ (f (y + t • u) - f (x + t • u)) - (f y - f x))
      (inner ℝ (g y - g x) u) 0)

/- translated_endpoint_difference_bound_with_quadratic_tail -/
#check (@_root_.ReasLib.Analysis.Convex.translatedDifference_quadratic_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y u : E) (t : ℝ),
    |(f (y + t • u) - f (x + t • u)) - (f y - f x)| ≤
      (L : ℝ) / 2 * ‖(y - x) + t • u‖ ^ (2 : ℕ) +
        ((L : ℝ) / 2 * ‖y - x‖ ^ (2 : ℕ) + (L : ℝ) / 2 * ‖t • u‖ ^ (2 : ℕ)))

/- centered_second_difference_bound_of_sub_affineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Convex.centeredSecondDifference_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c v : E),
    |f (c + v) + f (c - v) - 2 * f c| ≤ (L : ℝ) * ‖v‖ ^ (2 : ℕ))

/- translated_endpoint_difference_eq_centered_second_difference_sub -/
#check (@_root_.ReasLib.Analysis.Convex.translatedDifference_eq_centeredDifference :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y u : E) (t : ℝ),
    let d : E := y - x
    let h : E := t • u
    let c : E := x + (1 / 2 : ℝ) • (d + h)
    let a : E := (1 / 2 : ℝ) • (d + h)
    let b : E := (1 / 2 : ℝ) • (d - h)
    ((f (y + h) - f (x + h)) - (f y - f x)) =
      (f (c + a) + f (c - a) - 2 * f c) -
        (f (c + b) + f (c - b) - 2 * f c))

/- centered_second_difference_eq_corner_remainder_combination -/
#check (@_root_.ReasLib.Analysis.Convex.centeredDifference_eq_cornerRemainders :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E}
    (c a b : E),
    (f (c + a) + f (c - a) - 2 * f c) - (f (c + b) + f (c - b) - 2 * f c) =
      (f (c - a) - affineModelAt f g (c + a) (c - a)) -
        (f (c + b) - affineModelAt f g (c + a) (c + b)) -
        (f (c - b) - affineModelAt f g (c + a) (c - b)))

/- increment_difference_linearization_error_bound -/
#check (@_root_.ReasLib.Analysis.Convex.increment_linearization_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y h : E),
    |((f (y + h) - f y) - (f (x + h) - f x)) -
        inner ℝ (g (x + h) - g x) (y - x)| ≤
      (L : ℝ) * ‖y - x‖ ^ (2 : ℕ))

/- centered_second_difference_linearization_error_bound -/
#check (@_root_.ReasLib.Analysis.Convex.centeredDifference_linearization_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c a b : E),
    |((f (c + a) + f (c - a) - 2 * f c) - (f (c + b) + f (c - b) - 2 * f c)) -
        inner ℝ (g (c + a) - g (c - b)) (a - b)| ≤
      (L : ℝ) * ‖a - b‖ ^ (2 : ℕ))

/- centered_second_differenceProfile_sub_affineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Convex.centeredProfile_linearization_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c x y : E),
    |((f (c + y) + f (c - y) - 2 * f c) -
        ((f (c + x) + f (c - x) - 2 * f c) +
          inner ℝ (g (c + x) - g (c - x)) (y - x)))| ≤
      (L : ℝ) * ‖y - x‖ ^ (2 : ℕ))

/- centered_second_difference_polarization_reduction -/
#check (@_root_.ReasLib.Analysis.Convex.centeredDifference_eq_profileIncrement :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c a b : E),
    let u : E := (1 / 2 : ℝ) • (a + b)
    let v : E := (1 / 2 : ℝ) • (a - b)
    let F : E → ℝ := fun z ↦ f (c + z) + f (c - z) - 2 * f c
    (f (c + a) + f (c - a) - 2 * f c) - (f (c + b) + f (c - b) - 2 * f c) =
      (F (u + v) - F (-u + v)) - (F u - F (-u)))

/- centeredSecondDifferenceProfile_even -/
#check (@_root_.ReasLib.Analysis.Convex.centeredProfile_even :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c : E),
    let F : E → ℝ := fun z ↦ f (c + z) + f (c - z) - 2 * f c
    Function.Even F)

/- fourPointDifference_eq_symmetricIncrementEndpointGap -/
#check (@_root_.ReasLib.Analysis.Convex.fourPointDifference_eq_symmetricIncrement :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let Hv : E → ℝ := fun z ↦ f (z + v) - f (z - v)
    (f (c + (u + v)) + f (c - (u + v)) - 2 * f c) -
        (f (c + (u - v)) + f (c - (u - v)) - 2 * f c) =
      Hv (c + u) - Hv (c - u))

/- symmetricIncrement_subAffineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Convex.symmetricIncrement_affineModel_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (v x y : E),
    let Hv : E → ℝ := fun z ↦ f (z + v) - f (z - v)
    let Kv : E → E := fun z ↦ g (z + v) - g (z - v)
    |Hv y - affineModelAt Hv Kv x y| ≤
      (((2 * L : NNReal) : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ))

/- scalarSecantField_lipschitz_of_sub_affineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Convex.abs_scalarField_sub_le :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    {φ m : ℝ → ℝ} {K : NNReal}
    (hφ :
      ∀ s t,
        |φ t - affineModelAt φ m s t| ≤
          (K : ℝ) / 2 * ‖t - s‖ ^ (2 : ℕ)),
    ∀ s t, |m t - m s| ≤ (K : ℝ) * |t - s|)

/- lineRestriction_subAffineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Convex.lineRestriction_affineModel_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : NNReal} {F : E → ℝ} {G : E → E}
    (hF :
      ∀ x y,
        |F y - affineModelAt F G x y| ≤
          (K : ℝ) / 2 * ‖y - x‖ ^ (2 : ℕ))
    (c u : E),
    let φ : ℝ → ℝ := fun t ↦ F (c + t • u)
    let m : ℝ → ℝ := fun t ↦ inner ℝ (G (c + t • u)) u
    ∀ s t,
      |φ t - affineModelAt φ m s t| ≤
        (((K * ‖u‖₊ ^ (2 : ℕ) : NNReal) : ℝ) / 2) * ‖t - s‖ ^ (2 : ℕ))

/- lineDirectionPairing_bound -/
#check (@_root_.ReasLib.Analysis.Convex.lineDirectionPairing_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    {K : NNReal} {F : E → ℝ} {G : E → E}
    (hF :
      ∀ x y,
        |F y - affineModelAt F G x y| ≤
          (K : ℝ) / 2 * ‖y - x‖ ^ (2 : ℕ))
    (c u : E),
    let m : ℝ → ℝ := fun t ↦ inner ℝ (G (c + t • u)) u
    ∀ s t,
      |m t - m s| ≤
        (((K * ‖u‖₊ ^ (2 : ℕ) : NNReal) : ℝ)) * |t - s|)

/- symmetricIncrementLine_hasDerivAt -/
#check (@_root_.ReasLib.Analysis.Convex.symmetricIncrement_line_hasDerivAt :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let Hv : E → ℝ := fun z ↦ f (z + v) - f (z - v)
    let Kv : E → E := fun z ↦ g (z + v) - g (z - v)
    let φ : ℝ → ℝ := fun t ↦ Hv (c + t • u)
    let m : ℝ → ℝ := fun t ↦ inner ℝ (Kv (c + t • u)) u
    ∀ t, HasDerivAt φ (m t) t)

/- centeredSecondDifferenceProfile_directFourPoint_symmetricIncrementReduction -/
#check (@_root_.ReasLib.Analysis.Convex.centeredProfile_fourPoint_eq_increment :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let F : E → ℝ := fun z ↦ f (c + z) + f (c - z) - 2 * f c
    let ψ : ℝ → ℝ := fun t ↦ F (t • u + v) - F (t • u - v)
    |(F (u + v) - F (-u + v)) - (F u - F (-u))| = |ψ 1 - ψ 0|)

/- centeredSecondDifferenceProfile_symmetricIncrement_hasDerivAt -/
#check (@_root_.ReasLib.Analysis.Convex.centeredProfile_increment_hasDerivAt :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let F : E → ℝ := fun z ↦ f (c + z) + f (c - z) - 2 * f c
    let G : E → E := fun z ↦ g (c + z) - g (c - z)
    let ψ : ℝ → ℝ := fun t ↦ F (t • u + v) - F (t • u - v)
    let m : ℝ → ℝ := fun t ↦ inner ℝ (G (t • u + v) - G (t • u - v)) u
    ∀ t, HasDerivAt ψ (m t) t)

/- centeredSecondDifferenceProfile_symmetricPairing_rewrite -/
#check (@_root_.ReasLib.Analysis.Convex.centeredProfile_pairing_eq_add :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let G : E → E := fun z ↦ g (c + z) - g (c - z)
    ∀ t : ℝ,
      inner ℝ (G (t • u + v) - G (t • u - v)) u =
        inner ℝ (g (c + t • u + v) - g (c + t • u - v)) u +
          inner ℝ (g (c - t • u + v) - g (c - t • u - v)) u)

/- abs_derivAt_zero_le_of_bound -/
#check (@_root_.ReasLib.Analysis.Convex.abs_derivAt_zero_le_of_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    {φ : ℝ → ℝ} {m C : ℝ}
    (hderiv : HasDerivAt φ m 0)
    (hC : 0 ≤ C)
    (hbound : ∀ t, |φ t - φ 0| ≤ C * ‖t - 0‖),
    |m| ≤ C)

/- symmetricPairDirectionPairing_bound_of_translatedEndpointDifferenceBound -/
#check (@_root_.ReasLib.Analysis.Convex.symmetricPair_pairing_le_of_mixed_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (hmixed :
      ∀ x y h : E,
        |(f (y + h) - f (x + h)) - (f y - f x)| ≤
          (L : ℝ) * ‖y - x‖ * ‖h‖)
    (z u v : E),
    |inner ℝ (g (z + v) - g (z - v)) u| ≤ (2 * (L : ℝ)) * ‖u‖ * ‖v‖)

/- symmetricPairDirectionPairing_bound -/
#check (@_root_.ReasLib.Analysis.Convex.symmetricPair_pairing_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (z u v : E),
    |inner ℝ (g (z + v) - g (z - v)) u| ≤ (2 * (L : ℝ)) * ‖u‖ * ‖v‖)

/- centeredSecondDifferenceProfile_symmetricPairingBound -/
#check (@_root_.ReasLib.Analysis.Convex.centeredProfile_pairing_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let G : E → E := fun z ↦ g (c + z) - g (c - z)
    let m : ℝ → ℝ := fun t ↦ inner ℝ (G (t • u + v) - G (t • u - v)) u
    ∀ t, |m t| ≤ (2 * (L : ℝ)) * ‖(2 : ℝ) • v‖ * ‖u‖)

/- centeredSecondDifferenceProfile_directFourPointBound -/
#check (@_root_.ReasLib.Analysis.Convex.centeredProfile_fourPoint_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let F : E → ℝ := fun z ↦ f (c + z) + f (c - z) - 2 * f c
    |(F (u + v) - F (-u + v)) - (F u - F (-u))| ≤
      (2 * (L : ℝ)) * ‖(2 : ℝ) • u‖ * ‖v‖)

/- translatedEndpointDifference_mixedBound -/
#check (@_root_.ReasLib.Analysis.Convex.translatedDifference_mixed_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y h : E),
    |(f (y + h) - f (x + h)) - (f y - f x)| ≤
      (L : ℝ) * ‖y - x‖ * ‖h‖)

/- centeredSecondDifferenceProfile_symmetricDifferenceBound -/
#check (@_root_.ReasLib.Analysis.Convex.centeredProfile_fourPoint_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let F : E → ℝ := fun z ↦ f (c + z) + f (c - z) - 2 * f c
    |(F (u + v) - F (-u + v)) - (F u - F (-u))| ≤
      (2 * (L : ℝ)) * ‖(2 : ℝ) • u‖ * ‖v‖)

/- centered_second_difference_polarization_bound -/
#check (@_root_.ReasLib.Analysis.Convex.centeredDifference_polarization_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c a b : E),
    |(f (c + a) + f (c - a) - 2 * f c) - (f (c + b) + f (c - b) - 2 * f c)| ≤
      (L : ℝ) * ‖a + b‖ * ‖a - b‖)

/- translated_endpoint_difference_le_mul_norm_mul -/
#check (@_root_.ReasLib.Analysis.Convex.translatedDifference_smul_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y u : E) (t : ℝ),
    |(f (y + t • u) - f (x + t • u)) - (f y - f x)| ≤
      (L : ℝ) * ‖y - x‖ * ‖t • u‖)

/- norm_sub_le_of_inner_bound -/
#check (@_root_.ReasLib.Analysis.Convex.norm_field_sub_le_of_pairing_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y : E)
    (hinner :
      ∀ u : E, |inner ℝ (g y - g x) u| ≤ (L : ℝ) * ‖y - x‖ * ‖u‖),
    ‖g y - g x‖ ≤ (L : ℝ) * ‖y - x‖)

/- gradient_sub_inner_le_mul_norm_mul -/
#check (@_root_.ReasLib.Analysis.Convex.abs_field_sub_inner_le_of_affineModel_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y u : E),
    |inner ℝ (g y - g x) u| ≤ (L : ℝ) * ‖y - x‖ * ‖u‖)

/- symmetricIncrementDirectionPairing_bound -/
#check (@_root_.ReasLib.Analysis.Convex.symmetricIncrement_pairing_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E) (t : ℝ),
    let Kv : E → E := fun z ↦ g (z + v) - g (z - v)
    let m : ℝ → ℝ := fun s ↦ inner ℝ (Kv (c + s • u)) u
    |m t| ≤ (2 * (L : ℝ)) * ‖u‖ * ‖v‖)

/- symmetricIncrementDirectionPairing_boundOnIcc -/
#check (@_root_.ReasLib.Analysis.Convex.symmetricIncrement_pairing_bound_on_Icc :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (c u v : E),
    let Kv : E → E := fun z ↦ g (z + v) - g (z - v)
    let m : ℝ → ℝ := fun t ↦ inner ℝ (Kv (c + t • u)) u
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, |m t| ≤ (2 * (L : ℝ)) * ‖u‖ * ‖v‖)

/- sub_affineApproximation_isLittleO_of_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Calculus.affineModel_remainder_isLittleO :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    [CompleteSpace E]
    (x : E),
    (fun y ↦ f y - affineModelAt f g x y) =o[nhds x] fun y ↦ ‖y - x‖)

/- hasGradientAt_of_sub_affineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Calculus.hasGradientAt_of_affineModel_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    [CompleteSpace E]
    (x : E),
    HasGradientAt f (g x) x)

/- contDiffOne_of_hasGradientAt_and_lipschitzField -/
#check (@_root_.ReasLib.Analysis.Calculus.contDiff_one_of_hasGradientAt_of_lipschitz :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    [CompleteSpace E]
    (hgrad : ∀ x, HasGradientAt f (g x) x)
    (hLip : LipschitzWith L g),
    ContDiff ℝ 1 f)

/- gradient_eq_of_sub_affineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Calculus.gradient_eq_of_affineModel_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    [CompleteSpace E],
    ∇ f = g)

/- mem_contDiffOne_withLipschitzGradient_of_sub_affineApproximation_norm_sq_bound -/
#check (@_root_.ReasLib.Analysis.Calculus.contDiff_one_lipschitz_gradient_of_affineModel_bound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : NNReal} {f : E → ℝ} {g : E → E}
    (hquad : ∀ x y, |f y - affineModelAt f g x y| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    [CompleteSpace E],
    ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f))
