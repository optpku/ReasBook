/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_3
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Coin toss experiments

`CoinToss n p` records the experiment of `n` independent coin tosses with head probability `p`,
with heads represented by `true` and tails by `false`. Its product law is the `n`-fold product
`Measure.pi` of the Bernoulli trial `BernoulliTrial.coinTrial p`, and `headCount` and
`exactlyKHeads` name the number of heads and the event of getting exactly `k` heads.

The finite binomial count `card_filter_headCount_eq` and the iterated tuple mass
`law_singleton` are the counting and probability inputs for the binomial rule of the source.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

/-- A run of `n` independent coin tosses whose heads probability is `p`. -/
structure CoinToss where
  /-- The number of tosses. -/
  n : ℕ
  /-- The probability of heads on a single toss. -/
  p : unitInterval

namespace CoinToss

/-- The coin outcomes are a discrete measurable space. -/
instance : MeasurableSpace Bool := ⊤

/-- The coin outcomes carry the measurable-singleton structure. -/
instance : MeasurableSingletonClass Bool := ⟨fun _ ↦ sorry⟩

/-- The sample space of `T`: an assignment of an outcome to each of the `T.n` tosses. -/
def sampleSpace (T : CoinToss) : Type := Fin T.n → Bool

/-- The sample space of `T` is finite, with one outcome tuple per coordinate assignment. -/
instance sampleSpace.instFintype (T : CoinToss) : Fintype (sampleSpace T) :=
  inferInstanceAs (Fintype (Fin T.n → Bool))

/-- The sample space of `T` carries the product measurable space of its coordinates. -/
instance sampleSpace.instMeasurableSpace (T : CoinToss) : MeasurableSpace (sampleSpace T) :=
  inferInstanceAs (MeasurableSpace (Fin T.n → Bool))

/-- The probability of a single toss in the experiment `T`, as the Bernoulli trial on the
outcomes heads and tails with success associated to heads. -/
noncomputable def tossLaw (T : CoinToss) : Measure Bool := BernoulliTrial.coinTrial T.p

/-- The product distribution `P = P₁ⁱⁿ` of the `T.n` independent tosses of `T`. -/
noncomputable def law (T : CoinToss) : Measure (sampleSpace T) :=
  Measure.pi fun _ : Fin T.n ↦ tossLaw T

/-- The number of heads among the tosses recorded by `ω`. -/
def headCount (T : CoinToss) (ω : sampleSpace T) : ℕ :=
  (Finset.univ.filter fun i : Fin T.n ↦ ω i = BernoulliTrial.heads).card

/-- The event `A_k` that the experiment `T` produces exactly `k` heads. -/
def exactlyKHeads (T : CoinToss) (k : ℕ) : Set (sampleSpace T) :=
  {ω | headCount T ω = k}

/-- Membership in the exactly-`k`-heads event is equality of the head count with `k`. -/
theorem mem_exactlyKHeads (T : CoinToss) (k : ℕ) (ω : sampleSpace T) :
    ω ∈ exactlyKHeads T k ↔ headCount T ω = k := sorry

/-- The sample space of `n` tosses has `2 ^ n` elements. -/
theorem card_sampleSpace (T : CoinToss) : Fintype.card (sampleSpace T) = 2 ^ T.n := sorry

/-- The exact repetition of `n` coin tosses has probability law `P = P₁ⁱⁿ`. -/
theorem law_def (T : CoinToss) : law T = Measure.pi (fun _ : Fin T.n ↦ tossLaw T) := sorry

/-- The product coin law is a probability measure. -/
instance law.instIsProbabilityMeasure (T : CoinToss) : IsProbabilityMeasure (law T) := sorry

/-- The probability of a single tuple in the coin product law is `p ^ (number of heads) *
q ^ (number of tails)`, where `q = σ p`. -/
theorem law_singleton (T : CoinToss) (ω : sampleSpace T) :
    law T {ω} =
      (unitInterval.toNNReal T.p : ENNReal) ^ headCount T ω *
        (unitInterval.toNNReal (unitInterval.symm T.p) : ENNReal) ^ (T.n - headCount T ω) := sorry

/-- The exactly-`k`-heads event contains `Nat.choose T.n k` tuples, for `k ≤ T.n`. -/
theorem card_filter_headCount_eq (T : CoinToss) {k : ℕ} (hk : k ≤ T.n) :
    (Finset.univ.filter fun ω : sampleSpace T ↦ headCount T ω = k).card = Nat.choose T.n k := sorry

/-- The event `A_k` of exactly `k` heads has probability
`binom(n, k) pᵏ qⁿ⁻ᵏ`, where `q = σ p`. -/
theorem apply_exactlyKHeads (T : CoinToss) {k : ℕ} (hk : k ≤ T.n) :
    law T (exactlyKHeads T k) =
      (Nat.choose T.n k : ENNReal) * (unitInterval.toNNReal T.p : ENNReal) ^ k *
        (unitInterval.toNNReal (unitInterval.symm T.p) : ENNReal) ^ (T.n - k) := sorry

/-- For `p = q = 1 / 2`, every tuple in the sample space has the same probability `2⁻ⁿ`. -/
theorem fair_law_singleton (n : ℕ) (ω : Fin n → Bool) :
    law ⟨n, BernoulliTrial.fairCoinProb⟩ {ω} = ((2 : ENNReal) ^ n)⁻¹ := sorry

/-- For a fair coin, the product distribution is the uniform distribution on the sample space. -/
theorem fair_law_eq_uniform (n : ℕ) :
    law ⟨n, BernoulliTrial.fairCoinProb⟩ =
      Measure.pi (fun _ : Fin n ↦ uniformOn ({true, false} : Set Bool)) := sorry

/-- For a fair coin and `k ≤ n`, the event `A_k` has probability `binom(n, k) 2⁻ⁿ`. -/
theorem fair_apply_exactlyKHeads (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    law ⟨n, BernoulliTrial.fairCoinProb⟩ (exactlyKHeads ⟨n, BernoulliTrial.fairCoinProb⟩ k) =
      (Nat.choose n k : ENNReal) * ((2 : ENNReal) ^ n)⁻¹ := sorry

end CoinToss

end ProbabilityTheory
