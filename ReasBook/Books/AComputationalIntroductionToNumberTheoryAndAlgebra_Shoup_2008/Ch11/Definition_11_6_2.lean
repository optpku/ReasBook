/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
@[expose] public section
noncomputable section
open scoped ENNReal
namespace AntStatements.Ch11

def sourceFramePair (x advice : List ℤ) : List ℤ := (x.length : ℤ) :: (x ++ advice)

def sourceRecoveryInput (x y advice answer : List ℤ) : List ℤ :=
  (x.length : ℤ) :: x ++ (y.length : ℤ) :: y ++ (advice.length : ℤ) :: advice ++ answer

/-- Random self-reduction means a genuine finite resampling program whose marginal is a common random-instance law,
and a genuine finite recovery program preserving every valid solution. Auxiliary advice retains the reduction coins. -/
structure SourceRandomSelfReduction (valid : List ℤ → Prop) (solves : List ℤ → List ℤ → Prop) where
  targetLaw : PMF (List ℤ)
  target_valid : ∀ y ∈ targetLaw.support, valid y
  reduction : ANTLocal.RandomIntRAM.Program
  reduction_no_oracle : ANTLocal.RandomIntRAM.NoOracle reduction
  reductionC : ℕ
  reductionD : ℕ
  reduction_store : ∀ x, valid x → ANTLocal.RandomIntRAM.StoreBound reduction
    ANTLocal.RandomIntRAM.noOracles x reductionC reductionD
  reductionTimeK : ℕ
  reductionTimeDegree : ℕ
  reduction_time : ∀ x, valid x →
    ANTLocal.RandomIntRAM.expectedTime reduction ANTLocal.RandomIntRAM.noOracles x ≤
      (reductionTimeK * ((ANTLocal.IntRAM.serialize x).length + 1)^reductionTimeDegree : ℝ≥0∞)
  seedLaw : List ℤ → PMF (List ℤ × List ℤ)
  same_random_instance : ∀ x, valid x → (seedLaw x).map Prod.fst = targetLaw
  reduction_law : ∀ x, valid x → ∀ y advice,
    ANTLocal.RandomIntRAM.outcomeProbability reduction ANTLocal.RandomIntRAM.noOracles x
      (fun out => out = sourceFramePair y advice) = seedLaw x (y,advice)
  reduction_halts : ∀ x, valid x →
    ANTLocal.RandomIntRAM.outcomeProbability reduction ANTLocal.RandomIntRAM.noOracles x
      (fun out => ∃ y advice, out = sourceFramePair y advice) = 1
  recovery : ANTLocal.IntRAM.Program
  recoveryC : ℕ
  recoveryD : ℕ
  recoveryTimeK : ℕ
  recoveryTimeDegree : ℕ
  recovery_executes : ∀ x, valid x → ∀ y advice, (y,advice) ∈ (seedLaw x).support →
    ∀ answer, ∃ originalAnswer,
      ANTLocal.IntRAM.ComputesWithin recovery (sourceRecoveryInput x y advice answer) originalAnswer
        (recoveryTimeK * ((ANTLocal.IntRAM.serialize (sourceRecoveryInput x y advice answer)).length + 1)^recoveryTimeDegree)
        recoveryC recoveryD ∧ (solves y answer → solves x originalAnswer)

end AntStatements.Ch11
