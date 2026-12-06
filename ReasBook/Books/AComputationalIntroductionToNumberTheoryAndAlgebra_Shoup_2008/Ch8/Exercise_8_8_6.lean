/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceHashNotions
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- All three implications in printed Exercise8.63 use real parameters and actual conditional distances. -/
theorem variational_universal_relations {R S T R' S' T' : Type*}
    [Fintype R] [Nonempty R] [Fintype R'] [Nonempty R']
    [Fintype T] [Nonempty T] [Fintype T'] [Nonempty T']
    (hash : R → S → T) (hash' : R' → S' → T') (embed : T ↪ S')
    (ε ε' : ℝ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    (sourcePairwiseHash hash → sourceVariationalUniversal hash 0) ∧
    (sourceVariationalUniversal hash ε →
      sourceAlmostStronglyUniversal hash (1 / Fintype.card T + ε)) ∧
    (sourceAlmostUniversal hash ε → sourceVariationalUniversal hash' ε' →
      sourceVariationalUniversal (fun r : R × R' => fun s => hash' r.2 (embed (hash r.1 s)))
        (ε + ε')) := by sorry

end AntStatements.Ch8
