/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
import HigherDerivativeSendov_2026.Paper

open Polynomial

namespace SendovComparison

theorem rootExcess_le : type_of% @_root_.Polynomial.rootExcess_le :=
  @_root_.Polynomial.rootExcess_le

theorem sharpnessPolynomial_excess : type_of% @_root_.Polynomial.sharpnessPolynomial_excess :=
  @_root_.Polynomial.sharpnessPolynomial_excess

theorem sharpnessConstant_le : type_of% @_root_.Polynomial.sharpnessConstant_le :=
  @_root_.Polynomial.sharpnessConstant_le

theorem rootExcess_eq_iff : type_of% @_root_.Polynomial.rootExcess_eq_iff :=
  @_root_.Polynomial.rootExcess_eq_iff

theorem existsRootNearDerivativeCombination : type_of% @_root_.Polynomial.existsRootNearDerivativeCombination :=
  @_root_.Polynomial.existsRootNearDerivativeCombination

theorem rootConvexHullExcess_le : type_of% @_root_.rootConvexHullExcess_le :=
  @_root_.rootConvexHullExcess_le

theorem rootExcess_le_two_div_sqrt_three : type_of% @_root_.Polynomial.rootExcess_le_two_div_sqrt_three :=
  @_root_.Polynomial.rootExcess_le_two_div_sqrt_three

theorem rootExcess_eq_two_div_sqrt_three_iff : type_of% @_root_.Polynomial.rootExcess_eq_two_div_sqrt_three_iff :=
  @_root_.Polynomial.rootExcess_eq_two_div_sqrt_three_iff

theorem enclosingRadius_ge_sqrt_three_div_two : type_of% @_root_.Complex.enclosingRadius_ge_sqrt_three_div_two :=
  @_root_.Complex.enclosingRadius_ge_sqrt_three_div_two

theorem enclosingRadius_eq_sqrt_three_div_two_iff : type_of% @_root_.Complex.enclosingRadius_eq_sqrt_three_div_two_iff :=
  @_root_.Complex.enclosingRadius_eq_sqrt_three_div_two_iff

end SendovComparison
