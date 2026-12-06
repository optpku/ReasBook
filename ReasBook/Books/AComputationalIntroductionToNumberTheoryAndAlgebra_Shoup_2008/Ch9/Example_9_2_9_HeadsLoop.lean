/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_1_HaltsAlmostSurely

/-!
# The repeated head-waiting experiment of Example 9.2.9

Example 9.2.9 runs the loop `k ← 0; repeat b ← {0,1}; if b = 1 then k ← k + 1 until k = m` on a
fair coin. The experiment is modelled by an explicit coin tape `bit i j ω` (block `i`, draw `j`),
fair, measurable and independent on each block, where the `i`-th head occurs at the first draw of
block `i` showing `true`. The waiting time `count i` for that head and the total number of loop
iterations `totalHeads m = ∑_{i < m} count i` are concrete data; the probability-law and
expectation facts are separate statements.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The repeated fair-coin experiment behind Example 9.2.9: a probability measure `P`, a fair
independent coin tape split into blocks `bit i j` (one block of draws per head), and the waiting
time `count i` until the first head of block `i`. -/
structure HeadsLoop (Ω : Type u) [MeasurableSpace Ω] where
  /-- The underlying probability measure of the coin tape. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The coin tape: `bit i j ω` is the `(j + 1)`-st draw of the `i`-th block. -/
  bit : ℕ → ℕ → Ω → Bool
  /-- The waiting time `Lᵢ` for the first head of block `i`. -/
  count : ℕ → Ω → ℕ
  /-- `count i` includes the successful toss after the zero-based first-head index. -/
  realizes_count : ∀ (i : ℕ) (ω : Ω) (h : ∃ j : ℕ, bit i j ω = true), count i ω = Nat.find h + 1
  /-- Every draw of the tape is measurable. -/
  measurable_bit : ∀ i j, Measurable fun ω ↦ bit i j ω
  /-- Every realization of every block shows `true` at some draw, so the waiting time exists. -/
  hits : ∀ (i : ℕ) (ω : Ω), ∃ j : ℕ, bit i j ω = true
  /-- The coin is fair: `P {b = 1} = 1/2` at every draw. -/
  fair : ∀ i j, P {ω | bit i j ω = true} = (2 : ℝ≥0∞)⁻¹
  /-- The draws of each block are independent. -/
  independent : ∀ i, iIndepFun (fun j ↦ bit i j) P

namespace HeadsLoop

variable (H : HeadsLoop Ω)

/-- The total number of loop iterations to see `m` heads: `L = L₁ + ⋯ + Lₘ`, as the sum of the
waiting times of the first `m` blocks (empty sum for `m = 0`). -/
def totalHeads (m : ℕ) (ω : Ω) : ℕ := ∑ i ∈ Finset.range m, H.count i ω

/-- Every waiting time is finite at every realization. -/
theorem halts (i : ℕ) (ω : Ω) : ∃ j : ℕ, H.bit i j ω = true := H.hits i ω

/-- Build the repeated head-waiting experiment from an explicit fair, independent coin tape with
one independent block per head and an explicit first-head proof at every point. -/
def ofCoin (P : Measure Ω) [IsProbabilityMeasure P]
    (bit : ℕ → ℕ → Ω → Bool)
    (hmeas : ∀ i j, Measurable fun ω ↦ bit i j ω)
    (hhits : ∀ (i : ℕ) (ω : Ω), ∃ j : ℕ, bit i j ω = true)
    (hfair : ∀ i j, P {ω | bit i j ω = true} = (2 : ℝ≥0∞)⁻¹)
    (hindep : ∀ i, iIndepFun (fun j ↦ bit i j) P) : HeadsLoop Ω where
  P := P
  isProbabilityMeasure := (inferInstance : IsProbabilityMeasure P)
  bit := bit
  count := fun i ω ↦ Nat.find (hhits i ω) + 1
  realizes_count := fun _ _ _ ↦ rfl
  measurable_bit := hmeas
  hits := hhits
  fair := hfair
  independent := hindep

/-- The waiting times of the experiment constructed by `ofCoin` are the first draws showing
`true`: `count i ω = Nat.find (hhits i ω)`. -/
theorem ofCoin_count (P : Measure Ω) [IsProbabilityMeasure P]
    (bit : ℕ → ℕ → Ω → Bool)
    (hmeas : ∀ i j, Measurable fun ω ↦ bit i j ω)
    (hhits : ∀ (i : ℕ) (ω : Ω), ∃ j : ℕ, bit i j ω = true)
    (hfair : ∀ i j, P {ω | bit i j ω = true} = (2 : ℝ≥0∞)⁻¹)
    (hindep : ∀ i, iIndepFun (fun j ↦ bit i j) P) (i : ℕ) (ω : Ω) :
    (ofCoin P bit hmeas hhits hfair hindep).count i ω = Nat.find (hhits i ω) + 1 :=
  rfl

/-- The law of each waiting time is the geometric distribution shifted by one,
`Measure.map (· + 1) (geometricMeasure (1/2))`. -/
theorem count_law (i : ℕ) :
    HasLaw (H.count i)
      (Measure.map (fun k : ℕ ↦ k + 1)
        (geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval))) (Ω := Ω) H.P :=
  sorry

/-- The mass function of each waiting time: `P {Lᵢ = k} = 2⁻ᵏ` for `k ≥ 1`. -/
theorem count_mass (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    H.P {ω | H.count i ω = k} = (2 : ℝ≥0∞)⁻¹ ^ k :=
  sorry

/-- Each waiting time is measurable. -/
theorem measurable_count (i : ℕ) : Measurable (fun ω ↦ H.count i ω) :=
  sorry

/-- The expected waiting time for one head is `E[Lᵢ] = 2`. -/
theorem expected_count (i : ℕ) : ∫⁻ ω : Ω, (H.count i ω : ℝ≥0∞) ∂H.P = 2 :=
  sorry

/-- Finite sums of waiting times have the sum of the expected values as expectation:
`E[∑_{i ∈ s} Lᵢ] = ∑_{i ∈ s} E[Lᵢ]`. -/
theorem expected_finset_sum (s : Finset ℕ) :
    ∫⁻ ω : Ω, (∑ i ∈ s, H.count i ω : ℝ≥0∞) ∂H.P = ∑ i ∈ s, (2 : ℝ≥0∞) :=
  sorry

/-- `E[L] = 2m`: the total number of iterations to see `m` heads has expectation `2m`. -/
theorem expected_count_mul (m : ℕ) :
    ∫⁻ ω : Ω, (H.totalHeads m ω : ℝ≥0∞) ∂H.P = 2 * m :=
  sorry

/-- The expected running time is finite for every input `m`. -/
theorem expected_total_lt_top (m : ℕ) :
    ∫⁻ ω : Ω, (H.totalHeads m ω : ℝ≥0∞) ∂H.P < ⊤ :=
  sorry

/-- Layer-cake form of the expectation: `E[L] = ∑' k, P {k < L}`. -/
theorem expected_total_eq_tsum_tail (m : ℕ) :
    ∫⁻ ω : Ω, (H.totalHeads m ω : ℝ≥0∞) ∂H.P = ∑' k : ℕ, H.P {ω | k < H.totalHeads m ω} :=
  by sorry

end HeadsLoop

end ProbabilisticAlgorithm

end
