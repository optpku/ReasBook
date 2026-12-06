/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ConditionalProbability
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_2

/-!
# Remark 8.2.1: the ambient probability distribution of §8.2

The source bundle carries no separately printed statement numbered "Remark 8.2.1"; the locator
resolves to the opening sentence of §8.2, *Conditional probability and independence*: let `P` be a
probability distribution on a sample space `Ω`. Mathlib's `PMF Ω` (finite sample space `Ω`) is the
canonical owner; no new declaration is introduced. The source-facing setup block is below.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

universe u

public section

namespace ProbabilityTheory

namespace PMF

/- Remark 8.2.1: the opening setup of §8.2, *Conditional probability and independence*: `P` is a
probability distribution on a sample space `Ω`, with `Ω` finite. `PMF Ω` under `[Fintype Ω]` is the
mathlib owner of such a law, and the conditional law `ProbabilityTheory.PMF.condPMF` and the
conditional probability `ProbabilityTheory.PMF.condProb` are the project owners for the
section's later statements. The check below records the complete expected type of an arbitrary
probability mass function `P` on a finite sample space `Ω`. -/
#check (fun {Ω : Type u} [Fintype Ω] (P : PMF Ω) => P :
  ∀ {Ω : Type u}, Fintype Ω → PMF Ω → PMF Ω)

end PMF

end ProbabilityTheory
