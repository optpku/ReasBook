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

local instance (m : ℕ) : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
local instance (m : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin m)) := ⟨by intro; trivial⟩

/-- All four parts of the exercise with a uniformly random permutation. -/
theorem random_permutation_first_repeat (m : ℕ) [NeZero m] (s₀ : Fin m) :
    let μ := (PMF.uniformOfFintype (Equiv.Perm (Fin m))).toMeasure
    let Y := fun π : Equiv.Perm (Fin m) => sourceFirstRepeat (π : Fin m → Fin m) s₀
    (∀ π : Equiv.Perm (Fin m), sourceOrbit (π : Fin m → Fin m) s₀ (Y π) = s₀) ∧
    (∀ (i : ℕ) (s : Fin i → Fin m), Function.Injective (Fin.cons s₀ s) → ∀ t,
      let A := {π : Equiv.Perm (Fin m) | ∀ j : Fin i,
        sourceOrbit (π : Fin m → Fin m) s₀ (j.val + 1) = s j}
      μ.real ({π | sourceOrbit (π : Fin m → Fin m) s₀ (i + 1) = t} ∩ A) / μ.real A =
        if t ∈ Set.range s then 0 else 1 / ((m : ℝ) - i)) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ m →
      μ.real {π | n ≤ Y π} / μ.real {π | n - 1 ≤ Y π} =
        1 - 1 / ((m : ℝ) - n + 2)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ m →
      μ.real {π | n ≤ Y π} =
        ∏ i ∈ Finset.range (n - 1), (1 - 1 / ((m : ℝ) - i)) ∧
      μ.real {π | n ≤ Y π} = 1 - ((n - 1 : ℕ) : ℝ) / m) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ m → μ.real {π | Y π = n} = 1 / m) ∧
    (∫ π, (Y π : ℝ) ∂μ) = ((m : ℝ) + 1) / 2 := by sorry

end AntStatements.Ch8
