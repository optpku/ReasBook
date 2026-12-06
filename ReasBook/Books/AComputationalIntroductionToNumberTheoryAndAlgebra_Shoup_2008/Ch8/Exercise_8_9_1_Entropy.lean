/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENNReal.Real

/-!
# Min and Rényi entropy of a probability mass function

The reusable real-valued entropy owners behind Exercise 8.9.1 clauses (4) and (5) of the book:
for a probability mass function `p` on a finite value set `S`, with guessing probability
`γ = p.guessingProbability` and collision probability `β`, the source names

* the min entropy `PMF.minEntropy p = log₂ (1 / γ)`;
* the Rényi entropy `PMF.renyiEntropy p = log₂ (1 / β)`.

The collision probability `β = ∑ s, (p s) ^ 2` is owned by the canonical `PMF.selfCollision`,
valued in `ℝ≥0∞`; the entropy is real-valued, so it reads β through `(p.selfCollision).toReal`.
The base-2 logarithm is the named public owner `PMF.logTwo x = Real.log x / Real.log 2`.
All three are concrete real data; only the companion laws are proof obligations.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- `PMF.logTwo x = Real.log x / Real.log 2` is the base-`2` logarithm of a positive real number,
the expression `log₂` used by the source for the min and Rényi entropies. It is concrete real
data, not a proof obligation. -/
noncomputable def logTwo (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- Defining equation for `PMF.logTwo`: it is the quotient `Real.log x / Real.log 2`. -/
theorem logTwo_def (x : ℝ) : logTwo x = Real.log x / Real.log 2 :=
  sorry

/-- Exercise 8.9.1 (4): `PMF.minEntropy p` is the min entropy
`log₂ (1 / γ) = log₂ (1 / p.guessingProbability)` of a law `p` on a finite set `S`. This is concrete
real data computed from the guessing probability owner. -/
noncomputable def minEntropy [Fintype S] (p : PMF S) : ℝ :=
  logTwo (p.guessingProbability)⁻¹

/-- Exercise 8.9.1 (5): `PMF.renyiEntropy p` is the Rényi entropy `log₂ (1 / β)` of a law `p` on a
finite set `S`, where the collision probability is `β = ∑ s, (p s) ^ 2` in `ℝ≥0∞`, i.e. the
canonical owner `PMF.selfCollision`, and its real value is `β = ∑ s, (p s).toReal ^ 2`. This is
concrete real data computed from the collision probability owner. -/
noncomputable def renyiEntropy [Fintype S] (p : PMF S) : ℝ :=
  logTwo ((p.selfCollision).toReal)⁻¹

/-- Defining formula for `PMF.minEntropy`: `log₂ (1 / γ)`, i.e. `Real.log (γ)⁻¹ / Real.log 2`. -/
theorem minEntropy_def [Fintype S] (p : PMF S) :
    p.minEntropy = Real.log (p.guessingProbability)⁻¹ / Real.log 2 :=
  sorry

/-- Defining formula for `PMF.renyiEntropy`: `log₂ (1 / β)`, i.e.
`Real.log ((p.selfCollision).toReal)⁻¹ / Real.log 2`, where `β = PMF.selfCollision p`. -/
theorem renyiEntropy_def [Fintype S] (p : PMF S) :
    p.renyiEntropy = Real.log ((p.selfCollision).toReal)⁻¹ / Real.log 2 :=
  sorry

end PMF

end ProbabilityTheory
