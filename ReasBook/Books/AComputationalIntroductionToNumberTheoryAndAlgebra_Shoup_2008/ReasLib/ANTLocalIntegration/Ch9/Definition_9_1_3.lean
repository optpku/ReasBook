/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_1_ExecutionDistribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7_RunningTimeAndOutput

/-!
# Probability distributions modelling the execution of a probabilistic algorithm (§9.1)

Definition 9.1.3: to analyze a probabilistic algorithm `A` on a fixed input `x` one attaches a
probability distribution modelling that particular execution; the running time and the output are
then random variables on that distribution. The distribution is explicit data of the pair
`(A, x)`, not an ambient canonical measure.

The mathematical owner of the distribution is the execution distribution
`ProbabilisticAlgorithm.ExecutionDistribution Ω`: `Ω` is the sample space of exact execution paths,
`length ω` is the path length `|ω|`, `P` is the probability measure of the execution, and the
point-mass law `P {ω} = 2^{-(|ω| : ℤ)}` is recorded by `weight_apply` (with
`isProbabilityMeasure_mass` for normalization and total mass one, and
`haltsWithProbabilityOne_iff`).

The running time and the output random variables on that distribution are owned by
`ProbabilisticAlgorithm.RunningTimeAndOutput`: the running time is the derived path length
`Z ω = length ω` and the output is the explicit map `Y : Ω → V`, whose law is `outputLaw`.
-/

open MeasureTheory

universe u v

namespace ProbabilisticAlgorithm

/-!
Definition 9.1.3: canonical reuse of the execution distribution attached to the execution of a
probabilistic algorithm on a fixed input, together with its path length, measure and point-mass
law.
-/
#check ExecutionDistribution
#check ExecutionDistribution.length
#check ExecutionDistribution.P
#check ExecutionDistribution.ofLengthWeight
#check ExecutionDistribution.weight_apply
#check ExecutionDistribution.isProbabilityMeasure_mass
#check ExecutionDistribution.haltsWithProbabilityOne_iff

/-!
Definition 9.1.3: canonical reuse of the running time and output random variables associated with
such an execution distribution.
-/
#check RunningTimeAndOutput
#check RunningTimeAndOutput.Z
#check RunningTimeAndOutput.Y
#check RunningTimeAndOutput.outputLaw
#check RunningTimeAndOutput.outputLaw_hasLaw

end ProbabilisticAlgorithm

@[expose] public section
open ProbabilityTheory

namespace AntStatements.Ch9

/-- On the exact execution path space for a particular start state, each path
determines the time and the output of the driven execution. -/
def drivenExecutionObservables {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S)
    (w : sourceExactDrivenWords kind next start) : ℕ × Y :=
  (w.val.length, readOutput (sourceDriveWord kind next start w.val))

theorem drivenExecutionObservables_law {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S)
    (h : sourceHaltingMass (sourceExactDrivenWords kind next start) = 1) :
    (sourceExecLaw (sourceDrivenWordProgram kind next readOutput) start h).map
      (drivenExecutionObservables kind next readOutput start) =
        sourceDrivenTimeOutputLaw kind next readOutput start h := rfl

end AntStatements.Ch9
