/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceNoisyFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceDiscreteDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

def sourcePrimalityVerdict (test : SourcePrimalityTest) (n : ℕ) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (test.acceptProbability n)
    else 1 - ENNReal.ofReal (test.acceptProbability n)) (by sorry)

def sourcePrimeTrial (A : Finset ℕ) (hA : A.Nonempty) (test : SourcePrimalityTest) : PMF (ℕ × Bool) :=
  (PMF.uniformOfFinset A hA).bind fun n => (sourcePrimalityVerdict test n).map (fun b => (n,b))

def sourcePrimeRejection (A : Finset ℕ) (hA : A.Nonempty)
    (hprime : (A.filter Nat.Prime).Nonempty) (test : SourcePrimalityTest) : PMF (ℕ × (ℕ × Bool)) :=
  sourceRejectionLaw (sourcePrimeTrial A hA test) {o | o.2 = true} (by sorry)

def sourcePrimeOutput (A : Finset ℕ) (hA : A.Nonempty)
    (hprime : (A.filter Nat.Prime).Nonempty) (test : SourcePrimalityTest) : PMF ℕ :=
  (sourcePrimeRejection A hA hprime test).map (fun o => o.2.1)

def sourceRPOutput (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest) : PMF ℕ :=
  sourcePrimeOutput (Finset.Icc 2 m) (by sorry) (by sorry) test

def sourceRPLaw (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest) : PMF (ℕ × (ℕ × Bool)) :=
  sourcePrimeRejection (Finset.Icc 2 m) (by sorry) (by sorry) test

def sourcePrimeCounting (m : ℕ) : ℕ := ((Finset.Icc 2 m).filter Nat.Prime).card

def sourcePrimeWindow (ℓ : ℕ) : Finset ℕ := Finset.Icc (2 ^ (ℓ - 1)) (2 ^ ℓ - 1)

end AntStatements.Ch9
