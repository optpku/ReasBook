/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace AntStatements.Ch8


/-- Printed Theorem 8.12. Applying separate functions preserves mutual independence. -/
theorem independent_coordinate_functions {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω] {S T : ι → Type*}
    [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (T i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ∀ i, Ω → S i)
    (g : ∀ i, S i → T i) (hX : iIndepFun X μ) :
    iIndepFun (fun i ω => g i (X i ω)) μ := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro J A hA
      let B : ∀ i, Set (S i) := fun i ↦ Set.range (X i) ∩ (g i ⁻¹' A i)
      have hB (i : ι) : MeasurableSet (B i) :=
        ((Set.finite_range (X i)).inter_of_left (g i ⁻¹' A i)).measurableSet
      have he (i : ι) : X i ⁻¹' B i = (fun ω ↦ g i (X i ω)) ⁻¹' A i := by
        ext ω
        simp [B]
      simpa only [he] using hX.measure_inter_preimage_eq_mul J (sets := B) (fun i _ ↦ hB i)

end AntStatements.Ch8
