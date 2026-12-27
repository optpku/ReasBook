/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Regular
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Asymptotic
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Majorant
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_DirichletLSeries
public import Mathlib.Analysis.Analytic.Basic

/-! # Proposition 13.41 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

theorem summable_dirichletCharLSeries {𝔪 : Modulus K} {χ : DirichletChar K 𝔪} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔞 : (Ideal (𝓞 K))⁰ ↦
      dirichletCharCoeff 𝔪 χ 𝔞 / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s) := by
  exact NFRay.weighted _ (NFRay.bound 𝔪 χ) hs

theorem exists_analyticOn_dirichletCharLSeries_halfPlane {𝔪 : Modulus K}
    {χ : DirichletChar K 𝔪} (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ,
      AnalyticOn ℂ F {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
        ∀ s : ℂ, 1 < s.re → F s = dirichletCharLSeries 𝔪 χ s := by
  obtain ⟨c,h⟩ := NFRay.uniform_rate 𝔪
  exact NFRay.continue_of_rate 𝔪 c h hχ

end Modulus

end NumberField
