/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_3_Fibers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_7_2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Example 8.7.1: expected lookup cost in a hash table

Let `{Φ r}_{r ∈ R}` be a universal family of hash functions from `S` to `T`, with `m := |T|`, and
let `H` be a random key uniformly distributed over `R`. For a dictionary with entry set `I ⊆ S`
of size `n := |I|` and a queried word `s ∈ S`, the load
`L s = #{i ∈ I : Φ (H ω) s = Φ (H ω) i}` is the cost of looking up `s`. The concrete owner of
`L s` is `HashSetup.load`, and the source's universal hypothesis is the source-facing predicate
`HashFamily.IsUniversal Φ`, the extremal case `ε = 1/|T|` of `IsAlmostUniversal`.

The source computes `E[L s]` by linearity of expectation from the indicator variables
`C s i = 1` when `Φ (H ω) s = Φ (H ω) i`: by Theorem 8.16 (Theorem 8.4.4 of the source)
`E[C] = P[collision]`, which is `≤ 1/m` for `i ≠ s` and equals `1` for `i = s`. This gives
`E[L s] ≤ n/m` for `s ∉ I`, `E[L s] ≤ 1 + (n - 1)/m` for `s ∈ I`, and `E[L s] ≤ 1 + n/m` in any
case; if `m ≥ n` the expected cost is bounded by the constant `2`. The generic ε-bound
`E[L s] ≤ 1 + ε n` is the separate theorem `HashFamily.Exercise_8_7_3_load_expectation_le`.
-/

open MeasureTheory

public section

universe uR uS uT uΩ

namespace HashFamily

namespace HashSetup

variable {R : Type uR} {S : Type uS} {T : Type uT} {Ω : Type uΩ}
  [Fintype R] [Fintype S] [Fintype T] [DecidableEq T] [MeasurableSpace Ω] [MeasurableSpace R]

/-- The collision indicator `C s i`: it takes the value `1` exactly when `Φ (H ω) s = Φ (H ω) i`. -/
def collisionIndicator (B : HashSetup R S T Ω) (s i : S) (ω : Ω) : ℝ :=
  if B.Φ (B.H ω) s = B.Φ (B.H ω) i then 1 else 0

/-- The load `L s` is the sum `∑ i ∈ I, C s i` of the collision indicators over the entries. -/
theorem load_eq_sum_collisionIndicator (B : HashSetup R S T Ω) (I : Finset S) (s : S) (ω : Ω) :
    B.load I s ω = ∑ i ∈ I, B.collisionIndicator s i ω := sorry

/-- Theorem 8.16 applied to `C s i`: the expectation of the collision indicator equals the
probability `P[Φ (H ω) s = Φ (H ω) i]` of the collision event, i.e. `E[C s i] = P[collision]`. -/
theorem integral_collisionIndicator_eq (B : HashSetup R S T Ω) (s i : S)
    (hIndMeas : Measurable (B.collisionIndicator s i)) :
    (∫ ω, B.collisionIndicator s i ω ∂B.P) =
      (B.P {ω | B.Φ (B.H ω) s = B.Φ (B.H ω) i}).toReal := sorry

/-- For distinct `i ≠ s`, the universal property gives `E[C s i] ≤ 1/m`, where `m := |T|`. -/
theorem integral_collisionIndicator_le_of_ne {B : HashSetup R S T Ω} (s i : S) (hne : s ≠ i)
    [MeasurableSingletonClass R] (huniv : IsUniversal B.Φ) (hIndMeas : Measurable (B.collisionIndicator s i)) :
    (∫ ω, B.collisionIndicator s i ω ∂B.P) ≤ 1 / (Fintype.card T : ℝ) := sorry

/-- For the diagonal `i = s` the collision indicator is constantly `1`, so `E[C s s] = 1`. -/
theorem integral_collisionIndicator_self (B : HashSetup R S T Ω) (s : S)
    (hIndMeas : Measurable (B.collisionIndicator s s)) :
    (∫ ω, B.collisionIndicator s s ω ∂B.P) = 1 := sorry

/-- The case `s ∉ I` of Example 8.7.1: every summand is off-diagonal, so each is at most `1/m` and
the expected load satisfies `E[L s] ≤ n/m`. -/
theorem load_expectation_le_of_not_mem {B : HashSetup R S T Ω} (I : Finset S) (n : ℕ)
    (hn : I.card = n) (s : S) (hs : s ∉ I) [MeasurableSingletonClass R] (huniv : IsUniversal B.Φ)
    (hIndMeas : ∀ i ∈ I, Measurable (B.collisionIndicator s i))
    (hLoadMeas : Measurable (fun ω ↦ (B.load I s ω : ℝ)))
    (hLoadInt : Integrable (fun ω ↦ (B.load I s ω : ℝ)) B.P) :
    (∫ ω, (B.load I s ω : ℝ) ∂B.P) ≤ (n : ℝ) / (Fintype.card T : ℝ) := sorry

/-- The case `s ∈ I` of Example 8.7.1: the diagonal summand contributes `1` and the other
`n - 1` summands are at most `1/m`, so `E[L s] ≤ 1 + (n - 1)/m`. -/
theorem load_expectation_le_of_mem {B : HashSetup R S T Ω} (I : Finset S) (n : ℕ)
    (hn : I.card = n) (s : S) (hs : s ∈ I) [MeasurableSingletonClass R] (huniv : IsUniversal B.Φ)
    (hIndMeas : ∀ i ∈ I, Measurable (B.collisionIndicator s i))
    (hLoadMeas : Measurable (fun ω ↦ (B.load I s ω : ℝ)))
    (hLoadInt : Integrable (fun ω ↦ (B.load I s ω : ℝ)) B.P) :
    (∫ ω, (B.load I s ω : ℝ) ∂B.P) ≤ 1 + ((n : ℝ) - 1) / (Fintype.card T : ℝ) := sorry

/-- Example 8.7.1: for a universal family `Φ` and a key `H` uniform over `R`, a dictionary with
entries `I ⊆ S` of size `n` and any queried word `s ∈ S`, the expected lookup cost satisfies
`E[L s] ≤ 1 + n/m` with `m := |T|`. The positivity of `m` is the owner condition
`HashSetup.card_pos` carried by `B`. -/
theorem load_expectation_le {B : HashSetup R S T Ω} (I : Finset S) (n : ℕ)
    (hn : I.card = n) (s : S) [MeasurableSingletonClass R] (huniv : IsUniversal B.Φ)
    (hLoadMeas : Measurable (fun ω ↦ (B.load I s ω : ℝ)))
    (hLoadInt : Integrable (fun ω ↦ (B.load I s ω : ℝ)) B.P) :
    (∫ ω, (B.load I s ω : ℝ) ∂B.P) ≤ 1 + (n : ℝ) / (Fintype.card T : ℝ) := sorry

/-- Example 8.7.1, the constant bound: if `m ≥ n`, the expected cost of looking up any particular
word is bounded by the constant `2`. -/
theorem load_expectation_le_const_of_card_le {B : HashSetup R S T Ω} (I : Finset S) (n : ℕ)
    (hn : I.card = n) (s : S) [MeasurableSingletonClass R] (huniv : IsUniversal B.Φ) (hcard : n ≤ Fintype.card T)
    (hLoadMeas : Measurable (fun ω ↦ (B.load I s ω : ℝ)))
    (hLoadInt : Integrable (fun ω ↦ (B.load I s ω : ℝ)) B.P) :
    (∫ ω, (B.load I s ω : ℝ) ∂B.P) ≤ 2 := sorry

/-- The stored entries in the bucket indexed by `t` for the chosen key. -/
def dictionaryBucket (B : HashSetup R S T Ω) (I : Finset S) (t : T) (ω : Ω) : Finset S :=
  I.filter fun s ↦ B.Φ (B.H ω) s = t

/-- Searching the bucket selected by the queried word gives the correct membership decision. -/
theorem dictionaryBucket_search_iff (B : HashSetup R S T Ω) (I : Finset S) (s : S) (ω : Ω) :
    s ∈ B.dictionaryBucket I (B.Φ (B.H ω) s) ω ↔ s ∈ I := by
  simp [dictionaryBucket]

/-- The cost estimate counts the entries in the bucket that is actually searched. -/
theorem dictionaryBucket_card (B : HashSetup R S T Ω) (I : Finset S) (s : S) (ω : Ω) :
    (B.dictionaryBucket I (B.Φ (B.H ω) s) ω).card = B.load I s ω := by sorry

end HashSetup

end HashFamily
