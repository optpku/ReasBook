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

def sourceUniformHash {R S T : Type*} [Fintype R] [Fintype T]
    (hash : R → S → T) : Prop :=
  ∀ s t, ((Finset.univ.filter (fun r => hash r s = t)).card : ℝ) / Fintype.card R =
    1 / Fintype.card T

def sourcePairwiseHash {R S T : Type*} [Fintype R] [Fintype T]
    (hash : R → S → T) : Prop :=
  sourceUniformHash hash ∧ ∀ s t, s ≠ t → ∀ u v,
    ((Finset.univ.filter (fun r => hash r s = u ∧ hash r t = v)).card : ℝ) / Fintype.card R =
      1 / (Fintype.card T : ℝ)^2

def sourceAlmostUniversal {R S T : Type*} [Fintype R]
    (hash : R → S → T) (ε : ℝ) : Prop :=
  ∀ s t, s ≠ t → ((Finset.univ.filter (fun r => hash r s = hash r t)).card : ℝ) /
    Fintype.card R ≤ ε

def sourceAlmostStronglyUniversal {R S T : Type*} [Fintype R] [Fintype T]
    (hash : R → S → T) (ε : ℝ) : Prop :=
  sourceUniformHash hash ∧ ∀ s t, s ≠ t → ∀ u v,
    ((Finset.univ.filter (fun r => hash r s = u ∧ hash r t = v)).card : ℝ) /
      Fintype.card R ≤ ε / Fintype.card T

/-- Conditional distance computed from its actual uniform-key fiber probabilities. -/
def sourceVariationalUniversal {R S T : Type*} [Fintype R] [Fintype T]
    (hash : R → S → T) (ε : ℝ) : Prop :=
  sourceUniformHash hash ∧ ∀ s t, s ≠ t → ∀ u,
    (1 / 2) * ∑ v : T,
      |((Finset.univ.filter (fun r => hash r s = u ∧ hash r t = v)).card : ℝ) /
        (Finset.univ.filter (fun r => hash r s = u)).card - 1 / Fintype.card T| ≤ ε

end AntStatements.Ch8
