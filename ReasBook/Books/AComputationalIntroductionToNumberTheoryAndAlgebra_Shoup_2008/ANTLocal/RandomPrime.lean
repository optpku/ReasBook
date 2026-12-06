/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
/-! Source §10.3. Finite-fuel algorithms on candidate/witness streams and their
concrete rejection-sampling laws. Computational existence statements below use
finite fair-bit RAM programs with actual execution time; a law or cost is never
an instruction. -/
@[expose] public section
namespace ANTLocal.RandomPrime
open ANTLocal.Primality
open scoped BigOperators ENNReal
noncomputable section

/-- MR includes the special even cases and stops after the first failed round. -/
def mrVerdict (n k : ℕ) (witness : ℕ → ℕ) : Bool :=
  if n = 2 then true else if n ≤ 1 ∨ Even n then false else
    (List.range k).all (fun i => roundAccept n (witness i))

def roundsUntilReject : List Bool → ℕ
  | [] => 0
  | b :: bs => if b then 1 + roundsUntilReject bs else 1

def mrRounds (n k : ℕ) (witness : ℕ → ℕ) : ℕ :=
  if n = 2 ∨ n ≤ 1 ∨ Even n then 0 else
    roundsUntilReject ((List.range k).map (fun i => roundAccept n (witness i)))

def rpFuel (m k : ℕ) (candidate : ℕ → ℕ) (witness : ℕ → ℕ → ℕ)
    (fuel : ℕ) : Option ℕ :=
  ((List.range fuel).find? (fun i => decide (2 ≤ candidate i ∧ candidate i ≤ m) &&
    mrVerdict (candidate i) k (witness i))).map candidate

def twoStageFuel (m k : ℕ) (candidate : ℕ → ℕ → ℕ)
    (firstWitness : ℕ → ℕ → ℕ) (restWitness : ℕ → ℕ → ℕ)
    (outerFuel innerFuel : ℕ) : Option ℕ :=
  let inner := fun i => rpFuel m 1 (candidate i) (fun j _ => firstWitness i j) innerFuel
  let accepted := (List.range outerFuel).find? (fun i =>
    match inner i with
    | none => false
    | some n => mrVerdict n (k-1) (restWitness i))
  accepted.bind inner

/-- An actual RAM program's mass at each canonical singleton output. -/
def HasOutputLaw (P : RandomIntRAM.Program) (input : List ℤ)
    (mass : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, RandomIntRAM.outcomeProbability P RandomIntRAM.noOracles input
    (fun out => out = [(n : ℤ)]) = ENNReal.ofReal (mass n)

def rangeOutput (m : ℕ) (out : List ℤ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ m ∧ out = [(n : ℤ)]

def expectedRounds (n k : ℕ) : ℝ :=
  if n = 2 ∨ n ≤ 1 ∨ Even n then 0 else
    ∑ i ∈ Finset.range k, oneRoundProbability n ^ i

def firstMeanRounds (m k : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 m, expectedRounds n k) / ((m-1 : ℕ) : ℝ)

def firstCompositeMean (m k : ℕ) : ℝ :=
  (∑ n ∈ (Finset.Icc 2 m).filter (fun n => ¬ n.Prime), expectedRounds n k) /
    (((Finset.Icc 2 m).filter (fun n => ¬ n.Prime)).card : ℝ)

def secondStageHalt (m k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 m, rpMass m 1 n * acceptance n (k-1)
def secondStageBadHalt (m k : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 2 m).filter (fun n => ¬ n.Prime),
    rpMass m 1 n * acceptance n (k-1)
def twoStageMass (m k n : ℕ) : ℝ :=
  rpMass m 1 n * acceptance n (k-1) / secondStageHalt m k

/-- Sorted prime list and genuinely early-stopping trial divisions. -/
def smallPrimes (s : ℕ) : List ℕ :=
  (List.range (s+1)).filter Nat.Prime

def firstSmallDivisor (n s : ℕ) : Option ℕ :=
  (smallPrimes s).find? (fun p => decide (p ∣ n))

def trialCountAux (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => if p ∣ n then 1 else 1 + trialCountAux n ps

def trialCount (n s : ℕ) : ℕ := trialCountAux n (smallPrimes s)

def rough (n s : ℕ) : Prop := ∀ p ∈ smallPrimes s, ¬ p ∣ n

def mrsVerdict (n k s : ℕ) (witness : ℕ → ℕ) : Bool :=
  match firstSmallDivisor n s with
  | some p => decide (p = n)
  | none => mrVerdict n k witness

def mrsAcceptance (n k s : ℕ) : ℝ :=
  match firstSmallDivisor n s with
  | some p => if p = n then 1 else 0
  | none => acceptance n k

def mrsMass (m k s n : ℕ) : ℝ :=
  (if 2 ≤ n ∧ n ≤ m then mrsAcceptance n k s else 0) /
    (∑ j ∈ Finset.Icc 2 m, mrsAcceptance j k s)
def mrsGamma (m k s : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 2 m).filter (fun n => ¬ n.Prime), mrsMass m k s n

def sigma (m s : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 2 m).filter (fun n => rough n s)).card : ℝ) / ((m-1 : ℕ) : ℝ)
def kappa (m s : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 m, (trialCount n s : ℝ)) / ((m-1 : ℕ) : ℝ)
def trialTailProbability (m s i : ℕ) : ℝ :=
  (((Finset.Icc 2 m).filter (fun n => i ≤ trialCount n s)).card : ℝ) /
    ((m-1 : ℕ) : ℝ)

def mrsExpectedRounds (n k s : ℕ) : ℝ := by
  classical
  exact if rough n s then expectedRounds n k else 0

def mrsFirstMeanRounds (m k s : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 m, mrsExpectedRounds n k s) / ((m-1 : ℕ) : ℝ)

/-- Probability and conditional means are explicit finite uniform averages. -/
def candidateProbability (m : ℕ) (event : ℕ → Prop) : ℝ := by
  classical
  exact (((Finset.Icc 2 m).filter event).card : ℝ) / ((m-1 : ℕ) : ℝ)
def conditionalMeanRounds (m k s : ℕ) (event : ℕ → Prop) : ℝ := by
  classical
  exact (∑ n ∈ (Finset.Icc 2 m).filter event, mrsExpectedRounds n k s) /
    (((Finset.Icc 2 m).filter event).card : ℝ)

end
end ANTLocal.RandomPrime
