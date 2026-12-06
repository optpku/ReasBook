/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_2_EqualDegreeFactorization
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_5_LasVegas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_4_Ddf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop

/-! Legacy equal-degree execution specification and bookkeeping budgets
over the actual DDF trajectory. The count expressions are analytical
weights. The source's field-RAM execution bounds are in the main remark. -/

open Polynomial

@[expose] public section

universe u v

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F[X]]

structure EqualDegreeAlgorithm {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) where

  algorithm : ProbabilisticAlgorithm.Algorithm.{u, v} (EqualDegreeInput f ℓ k r)

  size : EqualDegreeInput f ℓ k r → ℕ

  equalDegreeFactorization : (I' : EqualDegreeInput f ℓ k r) → EqualDegreeFactorization I'

  is_probabilistic : ¬ algorithm.IsDeterministic

  runsInExpectedPolynomialTime : algorithm.RunsInExpectedPolynomialTime size

  output_eq_factors : ∀ I' : EqualDegreeInput f ℓ k r,
    (equalDegreeFactorization I').carrier = I'.factors

  output_correct : ∀ I' : EqualDegreeInput f ℓ k r, ∀ ω : algorithm.Ω I',
    algorithm.output I' ω = true

def EqualDegreeAlgorithm.ofAlgorithm {f : F[X]} {ℓ k r : ℕ} {I : EqualDegreeInput f ℓ k r}
    (algorithm : ProbabilisticAlgorithm.Algorithm.{u, v} (EqualDegreeInput f ℓ k r))
    (size : EqualDegreeInput f ℓ k r → ℕ)
    (equalDegreeFactorization : (I' : EqualDegreeInput f ℓ k r) → EqualDegreeFactorization I')
    (hprob : ¬ algorithm.IsDeterministic)
    (htime : algorithm.RunsInExpectedPolynomialTime size)
    (hfactors : ∀ I' : EqualDegreeInput f ℓ k r,
      (equalDegreeFactorization I').carrier = I'.factors)
    (hcorrect : ∀ I' : EqualDegreeInput f ℓ k r, ∀ ω : algorithm.Ω I',
      algorithm.output I' ω = true) :
    EqualDegreeAlgorithm I where
  algorithm := algorithm
  size := size
  equalDegreeFactorization := equalDegreeFactorization
  is_probabilistic := hprob
  runsInExpectedPolynomialTime := htime
  output_eq_factors := hfactors
  output_correct := hcorrect

omit [DecidableEq F[X]] in

theorem EqualDegreeAlgorithm.runsInExpectedPolynomialTime' {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I) :
    A.algorithm.RunsInExpectedPolynomialTime A.size :=
  A.runsInExpectedPolynomialTime

omit [DecidableEq F[X]] in

theorem EqualDegreeAlgorithm.not_isDeterministic {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I) :
    ¬ A.algorithm.IsDeterministic :=
  A.is_probabilistic

omit [DecidableEq F[X]] in

theorem EqualDegreeAlgorithm.factorization_eq {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I)
    (I' : EqualDegreeInput f ℓ k r) :
    (A.equalDegreeFactorization I').carrier = I'.factors :=
  A.output_eq_factors I'

omit [DecidableEq F[X]] in

theorem EqualDegreeAlgorithm.output_correct' {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I)
    (I' : EqualDegreeInput f ℓ k r) (ω : A.algorithm.Ω I') :
    A.algorithm.output I' ω = true ∧ (A.equalDegreeFactorization I').carrier = I'.factors :=
  sorry

def ddfStepCost (q : ℕ) (s : DdfState F) : ℕ := 2 * s.f.natDegree ^ 2 * Nat.size q

theorem ddfStepCost_def (q : ℕ) (s : DdfState F) :
    ddfStepCost q s = 2 * s.f.natDegree ^ 2 * Nat.size q :=
  sorry

noncomputable def ddfCost (q : ℕ) (D : DdfLoop F) : ℕ :=
  ∑ i ∈ Finset.range (ddfLoopLength q D), ddfStepCost q (ddfRun q D i)

theorem ddfCost_def (q : ℕ) (D : DdfLoop F) :
    ddfCost q D = ∑ i ∈ Finset.range (ddfLoopLength q D), ddfStepCost q (ddfRun q D i) :=
  sorry

noncomputable def ddfOutputCost (q : ℕ) (D : DdfLoop F) : ℕ := (ddfFactorList q D).length

theorem ddfOutputCost_def (q : ℕ) (D : DdfLoop F) :
    ddfOutputCost q D = (ddfFactorList q D).length :=
  sorry

noncomputable def ddfOps (q : ℕ) (D : DdfLoop F) : ℕ := ddfCost q D + ddfOutputCost q D

theorem ddfOps_def (q : ℕ) (D : DdfLoop F) :
    ddfOps q D = ddfCost q D + ddfOutputCost q D :=
  sorry

theorem one_le_ddfStepCost (q : ℕ) (s : DdfState F) (hq : 0 < q)
    (hd : 0 < s.f.natDegree) : 1 ≤ ddfStepCost q s :=
  sorry

theorem one_le_natSize {q : ℕ} (hq : 2 ≤ q) : 1 ≤ Nat.size q :=
  sorry

theorem ddfCost_pos {q : ℕ} (hq : 2 ≤ q) (D : DdfLoop F) : 0 < ddfCost q D :=
  sorry

theorem ddfOps_pos {q : ℕ} (hq : 2 ≤ q) (D : DdfLoop F) : 0 < ddfOps q D :=
  sorry

noncomputable def ddfExecution (q : ℕ) (D : DdfLoop F) :
    ProbabilisticAlgorithm.Algorithm.{u, 0} PUnit where
  Ω := fun _ ↦ PUnit
  measurableSpaceΩ := fun _ ↦ inferInstance
  P := fun _ ↦ MeasureTheory.Measure.dirac PUnit.unit
  prob := fun _ ↦ MeasureTheory.Measure.dirac.isProbabilityMeasure
  output := fun _ _ ↦ true
  time := fun _ _ ↦ ddfOps q D

theorem ddfExecution_output (q : ℕ) (D : DdfLoop F) (ω : (ddfExecution.{u} q D).Ω PUnit.unit) :
    (ddfExecution q D).output PUnit.unit ω = true :=
  sorry

theorem ddfExecution_time (q : ℕ) (D : DdfLoop F) :
    (ddfExecution q D).time PUnit.unit PUnit.unit = ddfOps q D :=
  sorry

theorem ddfExecution_isDeterministic (q : ℕ) (D : DdfLoop F) :
    (ddfExecution q D).IsDeterministic :=
  sorry

theorem ddfOps_le (q : ℕ) (D : DdfLoop F) (n : ℕ) (hdeg : D.f.natDegree ≤ n) :
    ddfOps q D ≤ (2 * n ^ 2 * Nat.size q + 1) * (2 * n + 2) :=
  sorry

def ddfOpsBound (n q : ℕ) : ℕ := (2 * n ^ 2 * Nat.size q + 1) * (2 * n + 2)

theorem ddfOpsBound_def (n q : ℕ) :
    ddfOpsBound n q = (2 * n ^ 2 * Nat.size q + 1) * (2 * n + 2) :=
  sorry

theorem ddfOps_isBoundedBy (q : ℕ) (D : DdfLoop F) (n : ℕ)
    (hdeg : D.f.natDegree ≤ n) :
    ddfOps q D ≤ ddfOpsBound n q :=
  sorry

end EdFComplexity

end
