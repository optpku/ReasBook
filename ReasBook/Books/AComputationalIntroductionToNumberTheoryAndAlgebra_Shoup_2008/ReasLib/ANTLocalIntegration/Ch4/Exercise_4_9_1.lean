/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exercise 4 9 1: source §§4.7–4.8, decimal/continued-fraction conventions explicit. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

noncomputable def euclidApproxError (n b i : ℕ) : ℝ :=
  (b : ℝ) / n + (Euclid.s n b i : ℝ) / (Euclid.t n b i : ℝ)

theorem euclid_approx_error_formula (n b i : ℕ) (hb : b < n)
    (hi : 1 ≤ i) (hi' : i ≤ Euclid.divisions n b + 1) :
    euclidApproxError n b i = (Euclid.r n b i : ℝ) / ((Euclid.t n b i : ℝ) * n) := by sorry

theorem euclid_approx_decrease_and_sign (n b i : ℕ) (hb : b < n)
    (hi : 1 ≤ i) (hi' : i ≤ Euclid.divisions n b) :
    |euclidApproxError n b (i + 1)| < |euclidApproxError n b i| ∧
      euclidApproxError n b i * euclidApproxError n b (i + 1) ≤ 0 ∧
      (i < Euclid.divisions n b → euclidApproxError n b i * euclidApproxError n b (i + 1) < 0) := by sorry

theorem euclid_approx_error_bound (n b : ℕ) (hb : b < n) :
    (∀ i : ℕ, 1 ≤ i → i ≤ Euclid.divisions n b →
      |euclidApproxError n b i| < 1 / (Euclid.t n b i : ℝ) ^ 2) ∧
      euclidApproxError n b (Euclid.divisions n b + 1) = 0 := by sorry

theorem euclid_close_fraction_is_convergent (n b : ℕ) (hb : b < n) (s t : ℤ) (ht : t ≠ 0)
    (hclose : |(b : ℝ) / n - (s : ℝ) / t| < 1 / (2 * (t : ℝ) ^ 2)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ Euclid.divisions n b + 1 ∧
      (s : ℝ) / t = -(Euclid.s n b i : ℝ) / (Euclid.t n b i : ℝ) := by sorry

theorem euclid_unique_best_fraction (n b i : ℕ) (hb : b < n)
    (hi : 2 ≤ i) (hi' : i ≤ Euclid.divisions n b + 1) (s t : ℤ)
    (ht : 0 < |t| ∧ |t| ≤ |Euclid.t n b i|)
    (hclose : |(b : ℝ) / n - (s : ℝ) / t| ≤ |euclidApproxError n b i|) :
    (s : ℝ) / t = -(Euclid.s n b i : ℝ) / (Euclid.t n b i : ℝ) := by sorry

end ANT.Ch4

end
