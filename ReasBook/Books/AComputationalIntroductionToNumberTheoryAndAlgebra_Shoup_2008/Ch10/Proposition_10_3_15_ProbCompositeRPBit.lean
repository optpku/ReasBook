/-
Authors: Yankun Wang
-/

module
public import Mathlib.Probability.UniformOn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_13_PrimeInterval
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PrimeGeneration

/-! Source §10.3.3, printed pages 319–320. Single-trial draws sample nonzero
residues. The final rejection-sampling output law is normalized by the sum
of the acceptance weights on the candidate interval. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section
namespace Ch10

def probCompositeRPBitCandidates (l : ℕ) : Set ℕ :=
  Set.Ico (2 ^ (l - 1)) (2 ^ l)

def probCompositeRPBitAccepts (n k : ℕ) (samples : Fin k → ZMod n) : Bool :=
  millerRabin n k samples

noncomputable def probCompositeRPBitResidueMeasure (l k : ℕ) :
    Measure (Σ n : ℕ, Fin k → ZMod n) :=
  (uniformOn (probCompositeRPBitCandidates l)).bind fun n ↦
    (uniformOn {a : Fin k → ZMod n | ∀ i, a i ≠ 0}).map fun a ↦ ⟨n, a⟩

def probCompositeRPBitAccepted (_l k : ℕ) : (Σ n : ℕ, Fin k → ZMod n) → Bool :=
  fun sample ↦ probCompositeRPBitAccepts sample.1 k sample.2

noncomputable def probCompositeRPBitTestProb (l k n : ℕ) : ℝ≥0∞ :=
  probCompositeRPBitResidueMeasure l k
    {sample | sample.1 = n ∧ probCompositeRPBitAccepted l k sample = true}

noncomputable def probCompositeRPBitOutputMeasure (l k : ℕ) : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal (ANTLocal.PrimeGeneration.bitMass l k n) • Measure.dirac n

def probCompositeRPBitOutputComposite (l _k : ℕ) : Set ℕ :=
  {n | n ∈ probCompositeRPBitCandidates l ∧ ¬ n.Prime}

noncomputable def probCompositeRPBit (l k : ℕ) : ℝ :=
  ANTLocal.PrimeGeneration.bitError l k

theorem probCompositeRPBit_eq_compositeOutput_toReal (l k : ℕ) :
    probCompositeRPBit l k =
      (probCompositeRPBitOutputMeasure l k (probCompositeRPBitOutputComposite l k)).toReal :=
  sorry

theorem probCompositeRPBit_nonneg (l k : ℕ) : 0 ≤ probCompositeRPBit l k := sorry

theorem probCompositeRPBit_le_one (l k : ℕ) : probCompositeRPBit l k ≤ 1 := sorry

theorem probCompositeRPBit_one_sub_pos {l : ℕ}
    (_h0 : 0 ≤ probCompositeRPBit l 1) (h1 : probCompositeRPBit l 1 < 1) :
    0 < 1 - probCompositeRPBit l 1 := sub_pos.mpr h1

theorem probCompositeRPBit_lt_one (l k : ℕ) (hl : 2 ≤ l) (hk : 1 ≤ k) :
    probCompositeRPBit l k < 1 := sorry

end Ch10
end
