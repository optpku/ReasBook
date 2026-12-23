/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_59
import ReasLib.Optimization.Optimality.CompositeLinearizationGap

noncomputable section

open scoped Gradient TotalVariationNotation
open ReasLib.Optimization.Optimality (HasHolderLowerModelOn)

universe u

namespace ConditionalGradientContraction

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper for Proposition 6.42: the chosen-dual linearized composite gap, expressed directly as
the feasible-point `EReal` supremum of the affine-composite gap over `S`. -/
abbrev linearizedCompositeGap
    (S : Set E) (Ψ : E → ℝ) (g : StrongDual ℝ E) (x0 : S) : EReal :=
  sSup ((fun x : E ↦ ((g (x0 - x) + Ψ x0 - Ψ x : ℝ) : EReal)) '' S)

end ConditionalGradientContraction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_42.lean
A Hölder affine lower model bounds total variation by the supremum of the corresponding
upper-gap expressions over the feasible set. A feasible minimizer and a uniform radius
bound give the composite optimality gap plus the Hölder remainder, under the coefficient
and exponent conditions in the second clause.
-/
#check (@_root_.ReasLib.Optimization.Optimality.linearModelTotalVariation_le_holderUpperGapSup :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f Ψ : E → ℝ} {x0 : S} {Gv ν : ℝ}
    (_hmodel :
      HasHolderLowerModelOn S f x0 (InnerProductSpace.toDualMap ℝ E (∇ f x0)) Gv ν),
    δ[S, f, Ψ](x0) ≤
      sSup
        ((fun x : E ↦
            ((f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) + Ψ x0 - Ψ x : ℝ) :
              EReal)) '' S))

#check (@_root_.ReasLib.Optimization.Optimality.linearModelTotalVariation_le_optimalityGap_add_holderError :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f Ψ : E → ℝ} {x0 : S} {Gv ν : ℝ}
    (_hmodel :
      HasHolderLowerModelOn S f x0 (InnerProductSpace.toDualMap ℝ E (∇ f x0)) Gv ν)
    {xStar : S} (_hxStar : IsMinOn (fun x : S ↦ f x + Ψ x) Set.univ xStar)
    {D : ℝ} (_hGv : 0 ≤ Gv) (_hν : 0 < 1 + ν)
    (_hdiam : ∀ ⦃x : E⦄, x ∈ S → ‖x - x0‖ ≤ D),
    δ[S, f, Ψ](x0) ≤
      (((f x0 + Ψ x0) - (f xStar + Ψ xStar) +
          Gv * Real.rpow D (1 + ν) / (1 + ν) : ℝ) : EReal))

#check (@_root_.ReasLib.Optimization.Optimality.linearModelTotalVariation_eq_compositeLinearizationGap :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (S : Set E) (f Ψ : E → ℝ) (x0 : S),
    δ[S, f, Ψ](x0) =
      ConditionalGradientContraction.linearizedCompositeGap S Ψ (InnerProductSpace.toDualMap ℝ E (∇ f x0)) x0)

#check (@_root_.ReasLib.Optimization.Optimality.HasHolderLowerModelOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    Set E → (E → ℝ) → E → StrongDual ℝ E → ℝ → ℝ → Prop)

#check (@_root_.ReasLib.Optimization.Optimality.HasHolderLowerModelOn.sub_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x0 : E} {g : StrongDual ℝ E} {Gv ν : ℝ}
    (_hmodel : HasHolderLowerModelOn S f x0 g Gv ν) {x : E} (_hx : x ∈ S),
    g (x0 - x) ≤
      f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν))

#check (@_root_.ReasLib.Optimization.Optimality.compositeLinearizationGap_le_holderUpperGapSup :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f Ψ : E → ℝ} {x0 : S} {g : StrongDual ℝ E} {Gv ν : ℝ}
    (_hmodel : HasHolderLowerModelOn S f x0 g Gv ν),
    ConditionalGradientContraction.linearizedCompositeGap S Ψ g x0 ≤
      sSup
        ((fun x : E ↦
            ((f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) + Ψ x0 - Ψ x : ℝ) :
              EReal)) '' S))

#check (@_root_.ReasLib.Optimization.Optimality.holderUpperGap_le_optimalityGap_add_holderError :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f Ψ : E → ℝ} {x0 : S} {g : StrongDual ℝ E} {Gv ν : ℝ}
    (_hmodel : HasHolderLowerModelOn S f x0 g Gv ν)
    {xStar : S} (_hxStar : IsMinOn (fun x : S ↦ f x + Ψ x) Set.univ xStar)
    {D : ℝ} (_hGv : 0 ≤ Gv) (_hν : 0 < 1 + ν)
    (_hdiam : ∀ ⦃x : E⦄, x ∈ S → ‖x - x0‖ ≤ D)
    {x : E} (_hx : x ∈ S),
    f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) + Ψ x0 - Ψ x ≤
      (f x0 + Ψ x0) - (f xStar + Ψ xStar) + Gv * Real.rpow D (1 + ν) / (1 + ν))

#check (@_root_.ReasLib.Optimization.Optimality.compositeLinearizationGap_le_optimalityGap_add_holderError :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f Ψ : E → ℝ} {x0 : S} {g : StrongDual ℝ E} {Gv ν : ℝ}
    (_hmodel : HasHolderLowerModelOn S f x0 g Gv ν)
    {xStar : S} (_hxStar : IsMinOn (fun x : S ↦ f x + Ψ x) Set.univ xStar)
    {D : ℝ} (_hGv : 0 ≤ Gv) (_hν : 0 < 1 + ν)
    (_hdiam : ∀ ⦃x : E⦄, x ∈ S → ‖x - x0‖ ≤ D),
    ConditionalGradientContraction.linearizedCompositeGap S Ψ g x0 ≤
      (((f x0 + Ψ x0) - (f xStar + Ψ xStar) +
          Gv * Real.rpow D (1 + ν) / (1 + ν) : ℝ) : EReal))

#check (@_root_.ReasLib.Optimization.Optimality.compositeLinearizationGap :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (S : Set E) → (E → ℝ) → StrongDual ℝ E → S → EReal)

#check (@_root_.ReasLib.Optimization.Optimality.compositeLinearizationGap_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (Ψ : E → ℝ) (g : StrongDual ℝ E) (x0 : S),
    ReasLib.Optimization.Optimality.compositeLinearizationGap S Ψ g x0 =
      sSup ((fun x : E ↦ ((g (x0 - x) + Ψ x0 - Ψ x : ℝ) : EReal)) '' S))

example {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (Ψ : E → ℝ) (g : StrongDual ℝ E) (x0 : S) :
    ConditionalGradientContraction.linearizedCompositeGap S Ψ g x0 =
      ReasLib.Optimization.Optimality.compositeLinearizationGap S Ψ g x0 :=
  rfl

end
