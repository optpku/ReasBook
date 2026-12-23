/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.RightDirectionalDerivative

universe u v

#check (_root_.HasOneSidedDirectionalDerivAt :
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    (X → Y) → Y → X → X → Prop)

#check (_root_.oneSidedDirectionalDeriv :
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    (X → Y) → X → X → Y)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/OneSidedDirectionalDeriv.lean
OneSidedDirectionalDeriv: the right directional derivative operation recovers the value
specified by the right directional derivative predicate. -/
#check (_root_.HasOneSidedDirectionalDerivAt.oneSidedDirectionalDeriv_eq :
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {v : Y} {x h : X},
    HasOneSidedDirectionalDerivAt F v x h → oneSidedDirectionalDeriv F x h = v)
