/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
import HigherDerivativeSendov_2026.Paper

open Polynomial

namespace SendovComparison

theorem rootExcess_eq_iff (s : ℕ) (p : ℂ[X]) (hs : 0 < s)
    (hdegree : p.natDegree = s + 1)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) =
      2 * (s : ℝ) / ((s : ℝ) + 1) ↔
    ∃ c a : ℂ, c ≠ 0 ∧ ‖a‖ = 1 ∧
      p = C c * (X - C a) * (X + C a) ^ s :=
  _root_.Polynomial.rootExcess_eq_iff s p hs hdegree hroots

theorem existsRootNearDerivativeCombination (s r : ℕ) (g : ℂ[X]) (a : ℂ)
    (hs : 2 ≤ s) (hr : 0 < r) (hdegree : g.natDegree = r)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (ha : ‖a‖ ≤ 1) :
    ∃ ζ : ℂ, ((X - C a) * derivative g + C (s : ℂ) * g).IsRoot ζ ∧
      ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) :=
  _root_.Polynomial.existsRootNearDerivativeCombination s r g a hs hr hdegree hroots ha

theorem enclosingRadius_ge_sqrt_three_div_two (lam w2 w3 w4 : ℂ)
    (hnorm : 1 ≤ ‖lam‖) (hsum : w2 + w3 + w4 = 2 * (1 + lam))
    (hpair : w2 * w3 + w2 * w4 + w3 * w4 = 6 * lam) :
    Real.sqrt 3 / 2 ≤ Metric.enclosingRadius {0, w2, w3, w4} :=
  _root_.Complex.enclosingRadius_ge_sqrt_three_div_two lam w2 w3 w4 hnorm hsum hpair

theorem enclosingRadius_eq_sqrt_three_div_two_iff (lam w2 w3 w4 : ℂ)
    (hnorm : 1 ≤ ‖lam‖) (hsum : w2 + w3 + w4 = 2 * (1 + lam))
    (hpair : w2 * w3 + w2 * w4 + w3 * w4 = 6 * lam) :
    Metric.enclosingRadius {0, w2, w3, w4} = Real.sqrt 3 / 2 ↔
      lam = 1 ∧
        (w2 * w3 * w4 = (88 + 4 * (Real.sqrt 2 : ℂ) * Complex.I) / 27 ∨
         w2 * w3 * w4 = (88 - 4 * (Real.sqrt 2 : ℂ) * Complex.I) / 27) :=
  _root_.Complex.enclosingRadius_eq_sqrt_three_div_two_iff lam w2 w3 w4 hnorm hsum hpair

-- These source statements elaborate the metric on ℂ through its normed field.
attribute [local instance 2000] SeminormedRing.toPseudoMetricSpace
  NonUnitalSeminormedRing.toSeminormedAddCommGroup
  NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing
  SeminormedCommRing.toNonUnitalSeminormedCommRing
  SeminormedCommRing.toSeminormedRing NormedCommRing.toSeminormedCommRing
  NormedField.toNormedCommRing

theorem rootExcess_le (p : ℂ[X]) (s : ℕ) (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) :
    Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) ≤
      2 * (s : ℝ) / ((s : ℝ) + 1) :=
  _root_.Polynomial.rootExcess_le p s hdegree hroots hs hsdegree

theorem sharpnessPolynomial_excess (s : ℕ) (hs : 0 < s) :
    Metric.excess ((sharpnessPolynomial s).rootSet ℂ)
      ((derivative^[s] (sharpnessPolynomial s)).rootSet ℂ) =
        2 * (s : ℝ) / ((s : ℝ) + 1) :=
  _root_.Polynomial.sharpnessPolynomial_excess s hs

theorem sharpnessConstant_le (s : ℕ) (hs : 0 < s) (c : ℝ)
    (hbound : ∀ p : ℂ[X], s < p.natDegree →
      p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
      Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) ≤ c) :
    2 * (s : ℝ) / ((s : ℝ) + 1) ≤ c :=
  _root_.Polynomial.sharpnessConstant_le s hs c hbound

theorem rootConvexHullExcess_le (p : ℂ[X]) (s : ℕ) (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) :
    Metric.excess (p.rootSet ℂ) (convexHull ℝ ((derivative^[s] p).rootSet ℂ)) ≤
      2 * (s : ℝ) / ((s : ℝ) + 1) :=
  _root_.rootConvexHullExcess_le p s hdegree hroots hs hsdegree

theorem rootExcess_le_two_div_sqrt_three (f : ℂ[X]) (hdegree : f.natDegree = 4)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    Metric.excess (f.rootSet ℂ) ((derivative (derivative f)).rootSet ℂ) ≤
      2 / Real.sqrt 3 :=
  _root_.Polynomial.rootExcess_le_two_div_sqrt_three f hdegree hroots

theorem rootExcess_eq_two_div_sqrt_three_iff (f : ℂ[X]) (hdegree : f.natDegree = 4)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    Metric.excess (f.rootSet ℂ) ((derivative (derivative f)).rootSet ℂ) =
      2 / Real.sqrt 3 ↔
    ∃ (c : ℂ) (θ : ℝ), c ≠ 0 ∧
      f = C c * (X - C (Complex.exp (Complex.I * (θ : ℂ)))) ^ 2 *
        (X ^ 2 + C (((2 : ℂ) / 3) * Complex.exp (Complex.I * (θ : ℂ))) * X +
          C (Complex.exp (2 * Complex.I * (θ : ℂ)))) :=
  _root_.Polynomial.rootExcess_eq_two_div_sqrt_three_iff f hdegree hroots

end SendovComparison
