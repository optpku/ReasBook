/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
attribute [local instance] Classical.propDecidable

/-- The first accepted alpha^2 delta is uniform on the smooth set, while delta has the size-biased coset law. -/
theorem sef_first_relation_and_coset_bias {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (A : Finset G) (hA : A.Nonempty) :
    ((sourceSEFFirstRelation A hA).map (fun o => o.1^2 * o.2)) = PMF.uniformOfFinset A hA ∧
    (∀ δ : G, (sourceSEFDeltaLaw A hA δ).toReal =
      sourceSEFShiftFraction A δ / (sourceSEFFraction A * Fintype.card G)) ∧
    (∀ δ : G,
      sourceSEFShiftFraction A δ =
        ((A ∩ sourceSquareCoset δ).card : ℝ) / (sourceSquareCoset δ).card ∧
      (sourceSEFDeltaLaw A hA).toMeasure.real (↑(sourceSquareCoset δ) : Set G) =
        sourceSEFShiftFraction A δ / (sourceSEFFraction A * sourceSquareCosetCount G)) := by sorry

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF pp. 427–428.



-/
