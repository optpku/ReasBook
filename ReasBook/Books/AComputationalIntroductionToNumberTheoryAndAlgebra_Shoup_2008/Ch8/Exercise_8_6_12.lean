/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceRandomOrbits
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- All five parts of the uniform random-map exercise use the actual m^m equiprobable maps. -/
theorem random_map_first_repeat (m : ℕ) [NeZero m] (s₀ : Fin m) :
    let μ := (PMF.uniformOfFintype (Fin m → Fin m)).toMeasure
    let Y := fun f => sourceFirstRepeat f s₀
    (∀ (i : ℕ) (s : Fin i → Fin m), Function.Injective (Fin.cons s₀ s) → ∀ t,
      μ.real ({f | sourceOrbit f s₀ (i + 1) = t} ∩ sourceOrbitPrefix s₀ s) /
        μ.real (sourceOrbitPrefix s₀ s) = 1 / m) ∧
    (∀ f n, 1 ≤ n → (n ≤ Y f ↔ Function.Injective (fun j : Fin n => sourceOrbit f s₀ j.val))) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ m →
      μ.real {f | n ≤ Y f} / μ.real {f | n - 1 ≤ Y f} = 1 - ((n - 1 : ℕ) : ℝ) / m) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ m →
      μ.real {f | n ≤ Y f} = ∏ i ∈ Finset.Icc 1 (n - 1), (1 - (i : ℝ) / m)) ∧
    (∀ n : ℕ, 1 ≤ n → μ.real {f | n ≤ Y f} ≤
      Real.exp (-((n : ℝ) * (n - 1) / (2 * m)))) ∧
    (∫ f, (Y f : ℝ) ∂μ) = ∑' n : ℕ, μ.real {f | n + 1 ≤ Y f} ∧
    (∫ f, (Y f : ℝ) ∂μ) ≤
      ∑' n : ℕ, Real.exp (-(((n : ℝ) + 1) * n / (2 * m))) := by sorry

def sourceExpTailSeries (m : ℕ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(((n : ℝ) + 1) * n / (2 * m)))

/-- The O and Omega bounds are uniform over every base point in each genuinely nonempty space. -/
theorem random_map_first_repeat_asymptotics :
    (sourceExpTailSeries =O[atTop] fun m : ℕ => Real.sqrt m) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ (hm : 0 < m),
      letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
      ∀ s₀ : Fin m,
      c * Real.sqrt m ≤ (∫ f : Fin m → Fin m, (sourceFirstRepeat f s₀ : ℝ)
        ∂(PMF.uniformOfFintype (Fin m → Fin m)).toMeasure) ∧
      (∫ f : Fin m → Fin m, (sourceFirstRepeat f s₀ : ℝ)
        ∂(PMF.uniformOfFintype (Fin m → Fin m)).toMeasure) ≤ C * Real.sqrt m := by sorry

end AntStatements.Ch8
