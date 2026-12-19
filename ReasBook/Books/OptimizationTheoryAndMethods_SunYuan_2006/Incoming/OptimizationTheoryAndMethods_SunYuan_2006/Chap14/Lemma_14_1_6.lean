/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_6

namespace SunYuan

noncomputable abbrev subdifferential {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (x : X) : Set (StrongDual ℝ X) :=
  subdifferentialAt f x

alias clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt :=
  _root_.clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt

alias clarkeDirectionalDerivReal_eq_oneSidedDirectionalDeriv_of_convexOn_of_locallyLipschitzAt :=
  _root_.clarkeDirectionalDerivReal_eq_oneSidedDirectionalDeriv_of_convexOn_of_locallyLipschitzAt

alias clarkeDirectionalDerivReal_le_oneSidedDirectionalDeriv_of_convexOn_of_closedBallLipschitz :=
  _root_.clarkeDirectionalDerivReal_le_oneSidedDirectionalDeriv_of_convexOn_of_closedBallLipschitz

alias clarkeDirectionalDeriv_toReal_eq_oneSidedDirectionalDeriv_of_convexOn_of_locallyLipschitzAt :=
  _root_.clarkeDirectionalDeriv_toReal_eq_oneSidedDirectionalDeriv_of_convexOn_of_locallyLipschitzAt

alias clarkeQuotient_eventually_le_of_lt_oneSidedDirectionalDeriv_of_convexOn_of_closedBallLipschitz :=
  _root_.clarkeQuotient_eventually_le_of_lt_oneSidedDirectionalDeriv_of_convexOn_of_closedBallLipschitz

alias convexOn_along_ray :=
  _root_.convexOn_along_ray

alias convex_hasOneSidedDirectionalDerivAt_along_ray :=
  _root_.convex_hasOneSidedDirectionalDerivAt_along_ray

alias convex_secantQuotient_monotone_along_ray :=
  _root_.convex_secantQuotient_monotone_along_ray

alias eventually_secantQuotient_le_of_lt_oneSidedDirectionalDeriv :=
  _root_.eventually_secantQuotient_le_of_lt_oneSidedDirectionalDeriv

alias mem_subdifferential_iff :=
  _root_.mem_subdifferentialAt_iff

alias mem_subdifferential_iff_le_oneSidedDirectionalDeriv_of_convexOn :=
  _root_.mem_subdifferential_iff_le_oneSidedDirectionalDeriv_of_convexOn

alias oneSidedDirectionalDeriv_le_secant_along_ray_of_convexOn :=
  _root_.oneSidedDirectionalDeriv_le_secant_along_ray_of_convexOn

alias secantQuotient_le_fixedBase_add_of_closedBallLipschitz :=
  _root_.secantQuotient_le_fixedBase_add_of_closedBallLipschitz

end SunYuan
