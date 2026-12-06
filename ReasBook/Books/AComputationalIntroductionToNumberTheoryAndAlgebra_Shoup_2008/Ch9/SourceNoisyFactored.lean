/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The only tester assumptions are its genuine one-sided acceptance probabilities. -/
structure SourcePrimalityTest where
  acceptProbability : ℕ → unitInterval
  accept_prime : ∀ p : ℕ, p.Prime → acceptProbability p = 1
  reject_one : acceptProbability 1 = 0

def sourcePrimalityFlags (test : SourcePrimalityTest) (ns : List ℕ) : PMF (Fin ns.length → Bool) :=
  PMF.ofFintype (fun flags => ∏ i : Fin ns.length,
    if flags i then ENNReal.ofReal (test.acceptProbability ns[i])
    else 1 - ENNReal.ofReal (test.acceptProbability ns[i])) (by sorry)

abbrev SourceNoisyRFNInput (m : ℕ) :=
  Σ ns : SourceRSPath m, (Fin ns.val.length → Bool) × Fin m

instance sourceNoisyRFNSingleton (m : ℕ) : MeasurableSingletonClass (SourceNoisyRFNInput m) := by sorry

def sourceNoisyRFNTrial (m : ℕ) [NeZero m] (test : SourcePrimalityTest) : PMF (SourceNoisyRFNInput m) :=
  (sourceRSPathLaw m (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))).bind fun ns =>
    (sourcePrimalityFlags test ns.val).bind fun flags =>
      (PMF.uniformOfFintype (Fin m)).map (fun x => ⟨ns,flags,x⟩)

def sourceNoisyRFNFactors {m : ℕ} (o : SourceNoisyRFNInput m) : List ℕ :=
  ((List.ofFn (fun i : Fin o.1.val.length => (o.1.val[i], o.2.1 i))).filter
    (fun a => a.2)).map Prod.fst

def sourceNoisyRFNError {m : ℕ} (o : SourceNoisyRFNInput m) : Prop :=
  ∃ i : Fin o.1.val.length, o.2.1 i = true ∧ ¬ (o.1.val[i]).Prime

def sourceNoisyRFNAccept {m : ℕ} : Set (SourceNoisyRFNInput m) :=
  {o | (sourceNoisyRFNFactors o).prod ≤ m ∧ o.2.2.val + 1 ≤ (sourceNoisyRFNFactors o).prod}

def sourceNoisyRFNFinal (m : ℕ) [NeZero m] (test : SourcePrimalityTest) : PMF (List ℕ × Bool) :=
  (sourceAcceptedLaw (sourceNoisyRFNTrial m test) sourceNoisyRFNAccept (by sorry)).map
    (fun o => (sourceNoisyRFNFactors o, decide (sourceNoisyRFNError o)))

def sourceRFNDelta (m : ℕ) [NeZero m] (test : SourcePrimalityTest) : ℝ :=
  (sourceNoisyRFNTrial m test).toMeasure.real {o | sourceNoisyRFNError o}

def sourceFalsePositiveBound (test : SourcePrimalityTest) (ε : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → (test.acceptProbability n : ℝ) ≤ ε

end AntStatements.Ch9
