/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_1
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Sophie Germain density hypothesis of Algorithm AKS

The step-2 running-time analysis of Algorithm AKS (Chapter 21) is conditional on Conjecture 5.24
(Shoup), the asymptotic count of Sophie Germain primes `π⁎(x) ∼ C * x / (log x)^2` with the
canonical constant `C = Nat.sophieGermainConstant` of Conjecture 5.9.1.

This module records that conjectured shape as the reusable hypothesis `AKS.SophieGermainDensity C`
for an explicit constant `C`, so that later Chapter 21 running-time items can condition on it
without repeating the asymptotic expression inline. The canonical owner of the conjecture itself
remains `Nat.sophieGermain_isEquivalent` in `Ch5.Conjecture_5_9_1`.
-/

@[expose] public section

namespace AKS

open Filter
open scoped Asymptotics

/-- The Sophie Germain density hypothesis `π⁎(x) ∼ C * x / (log x)^2` of Conjecture 5.24
(Conjecture 5.9.1) for an explicit real constant `C`, where
`π⁎(x) = Nat.sophieGermainCountingReal x` counts the Sophie Germain primes up to `x`.
This is the hypothesis used in the step-2 size estimate of Algorithm AKS. -/
def SophieGermainDensity (C : ℝ) : Prop :=
  Asymptotics.IsEquivalent atTop
    (fun x : ℝ ↦ (Nat.sophieGermainCountingReal x : ℝ))
    (fun x : ℝ ↦ C * x / Real.log x ^ 2)

/-- Unfolding specification of `AKS.SophieGermainDensity`: for any constant `C`, the hypothesis
holds exactly when `π⁎(x) ∼ C * x / (log x)^2` as `x → ∞`. -/
theorem sophieGermainDensity_iff (C : ℝ) :
    SophieGermainDensity C ↔
      Asymptotics.IsEquivalent atTop
        (fun x : ℝ ↦ (Nat.sophieGermainCountingReal x : ℝ))
        (fun x : ℝ ↦ C * x / Real.log x ^ 2) :=
  Iff.rfl

/-- Bridge from Conjecture 5.9.1 to the reusable hypothesis: the asymptotic
`π⁎(x) ∼ Nat.sophieGermainConstant * x / (log x)^2` of `Nat.sophieGermain_isEquivalent` is exactly
`AKS.SophieGermainDensity Nat.sophieGermainConstant`. -/
theorem sophieGermainDensity_of_isEquivalent (h : Nat.sophieGermain_isEquivalent) :
    SophieGermainDensity Nat.sophieGermainConstant := by
  simpa only [SophieGermainDensity, Nat.sophieGermain_isEquivalent] using h

/-- Rewrite the explicitly assumed conjecture in its asymptotic form. -/
theorem sophieGermainDensity_constant (h : Nat.sophieGermain_isEquivalent) :
    Asymptotics.IsEquivalent atTop
      (fun x : ℝ ↦ (Nat.sophieGermainCountingReal x : ℝ))
      (fun x : ℝ ↦ Nat.sophieGermainConstant * x / Real.log x ^ 2) := by
  simpa only [Nat.sophieGermain_isEquivalent] using h

end AKS
