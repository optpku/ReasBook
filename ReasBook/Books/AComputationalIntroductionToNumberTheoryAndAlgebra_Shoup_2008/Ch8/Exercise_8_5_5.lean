/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- The experiment takes three million independent flips of each coin and chooses the closer empirical bias. -/
def nearestEmpiricalCoin (X : Fin 3 → Fin 3000000 → Bool) : Bool :=
  let avg := fun i : Fin 3 => ((Finset.univ.filter (fun j => X i j)).card : ℝ) / 3000000
  decide (|avg 2 - avg 0| ≤ |avg 2 - avg 1|)

/-- True denotes p3=p1; the error guarantee is for the concrete experiment, not an assumed cost model. -/
theorem three_biased_coins_identification {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hgap : 1 / 100 < |p 0 - p 1|) (hthird : p 2 = p 0 ∨ p 2 = p 1)
    (X : Fin 3 → Fin 3000000 → Ω → Bool)
    (hheads : ∀ i j, μ.real {ω | X i j ω = true} = p i)
    (hind : iIndepFun (fun ij : Fin 3 × Fin 3000000 => X ij.1 ij.2) μ) :
    μ.real {ω | nearestEmpiricalCoin (fun i j => X i j ω) ≠ decide (p 2 = p 0)} ≤
      ((10 : ℝ) ^ 12)⁻¹ := by sorry

end AntStatements.Ch8
