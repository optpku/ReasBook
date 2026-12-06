/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_9_1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! Source-specialized output laws for Sophie primes, arithmetic progressions,
and fixed-bit primes. Conjectures remain explicit mathematical hypotheses.
The amplified Sophie design retains the printed piStar/pi bound: see source notes. -/
@[expose] public section
noncomputable section
namespace ANTLocal.PrimeGeneration
open ANTLocal.Primality ANTLocal.RandomPrime Filter Asymptotics
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def Sophie (n : ℕ) : Prop := n.Prime ∧ (2*n+1).Prime
def sophieCount (m : ℕ) : ℕ := ((Finset.Icc 2 m).filter Sophie).card

def SophieConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto ANT.Ch5.commonConstantPartial atTop (nhds C) ∧
    (fun m : ℕ => (sophieCount m : ℝ)) ~[atTop]
      (fun m : ℕ => C * m / Real.log m^2)

def normalizedMass (window : Finset ℕ) (weight : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if n ∈ window then weight n else 0) / ∑ j ∈ window, weight j

def pairWeight (k n : ℕ) : ℝ := acceptance n k * acceptance (2*n+1) k
def sophieMass (m k n : ℕ) : ℝ := normalizedMass (Finset.Icc 2 m) (pairWeight k) n

def badSophieMass (m : ℕ) (mass : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 2 m).filter (fun n => ¬ Sophie n), mass n

/-- First screen both numbers with one round, then test both for k+2ell-1
additional rounds; at the finitely many m<9 use an exact small table. -/
def enhancedSophieMass (m k n : ℕ) : ℝ :=
  if m < 9 then normalizedMass ((Finset.Icc 2 m).filter Sophie) (fun _ => 1) n
  else sophieMass m (k+2*ANTLocal.IntRAM.bitLength m) n

def sievedPairWeight (k s n : ℕ) : ℝ :=
  mrsAcceptance n k s * mrsAcceptance (2*n+1) k s

def sievedSophieMass (m k n : ℕ) : ℝ :=
  if m < 9 then enhancedSophieMass m k n else
    normalizedMass (Finset.Icc 2 m)
      (sievedPairWeight (k+2*ANTLocal.IntRAM.bitLength m) (ANTLocal.IntRAM.bitLength m)) n

def roughPairCount (x : ℝ) (y : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => rough n y ∧ rough (2*n+1) y)).card

def primesInAP (x : ℝ) (d a : ℕ) : ℕ :=
  ((Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % d = a % d)).card

def li (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, 1 / Real.log t

/-- Exactly source Conjecture5.22; no conjectural theorem is imported as a fact. -/
def ProgressionConjecture : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ d a : ℕ, 2 ≤ d → Nat.Coprime a d →
    |(primesInAP x d a:ℝ) - li x / Nat.totient d| ≤
      Real.sqrt x * (Real.log x + 2*Real.log d)

def progressionWindow (q m : ℕ) : Finset ℕ :=
  (Finset.Icc 2 m).filter (fun n => n % q = 1 % q)
def progressionMass (q m k n : ℕ) : ℝ :=
  normalizedMass (progressionWindow q m)
    (fun j => mrsAcceptance j k (ANTLocal.IntRAM.bitLength m)) n

def bitWindow (ell : ℕ) : Finset ℕ := Finset.Icc (2^(ell-1)) (2^ell-1)
def bitMass (ell k n : ℕ) : ℝ := normalizedMass (bitWindow ell) (fun j => acceptance j k) n
def sievedBitMass (ell k n : ℕ) : ℝ :=
  normalizedMass (bitWindow ell) (fun j => mrsAcceptance j k ell) n

def bitError (ell k : ℕ) : ℝ :=
  ∑ n ∈ (bitWindow ell).filter (fun n => ¬ n.Prime), bitMass ell k n

end ANTLocal.PrimeGeneration
end
