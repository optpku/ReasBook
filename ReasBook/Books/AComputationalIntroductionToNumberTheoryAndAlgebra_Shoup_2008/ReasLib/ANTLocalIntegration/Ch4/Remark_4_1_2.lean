/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_2

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Remark 4.1.2: the naive cubic running-time estimate for Euclid's algorithm

Source (Shoup, §4.1, Remark 4.1.2). Suppose `a` and `b` are `ℓ`-bit numbers. The number of
divisions performed by Euclid's algorithm is the `λ` of Theorem 4.1.1, which is `O(ℓ)`. Each
division involves numbers of `ℓ` bits or fewer, so takes time `O(ℓ ^ 2)`, giving a total running
time of `O(ℓ ^ 3)`. The remark notes that this cubic estimate is far off the mark (see
Theorem 4.1.2): the cost of a division depends on the length of the quotient, and a larger
quotient also means more progress towards termination.

Formal reading: `λ` is the concrete `EuclidSequenceData.stepCount` of the sequence
`seqOfPos hb hab` on `(a, b)`, the asymptotic variable `ℓ` is the input bit length (`ℕ` with
`atTop`), and the per-division cost is an explicit cost model `c : ℕ → ℝ`, which is required to
be `O(ℓ ^ 2)` uniformly over the divisions. The naive total is the product function
`ℓ ↦ (λ : ℝ) * c ℓ`. The closing prose of the remark is a pointer to Theorem 4.1.2, not a
separate assertion.
-/

@[expose] public section

namespace EuclidSequence

open Filter Asymptotics

/-- The naive running-time predicate of Remark 4.1.2: the total time `T`, as a function of the
input bit length `ℓ`, is `O(ℓ ^ 3)`. -/
def NaiveTimeBound (T : ℕ → ℝ) : Prop :=
  T =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3)

/-- Definitional characterization of the naive running-time predicate of Remark 4.1.2. -/
theorem NaiveTimeBound_iff (T : ℕ → ℝ) :
    NaiveTimeBound T ↔ T =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3) :=
  Iff.rfl

/-- The naive total running time of Remark 4.1.2 for the input `(a, b)` with `0 < b ≤ a`: the
division count `λ` of the Euclidean sequence `seqOfPos hb hab` times the per-division cost model
`c : ℕ → ℝ`, as a function of the input bit length `ℓ`. -/
noncomputable def naiveTime (c : ℕ → ℝ) {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) : ℕ → ℝ :=
  fun ℓ ↦ ((seqOfPos hb hab).stepCount : ℝ) * c ℓ

/-- Defining equation of `naiveTime`: the naive total at bit length `ℓ` is `λ * c ℓ`. -/
@[simp]
theorem naiveTime_def (c : ℕ → ℝ) {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) (ℓ : ℕ) :
    naiveTime c hb hab ℓ = ((seqOfPos hb hab).stepCount : ℝ) * c ℓ :=
  rfl

/-- Remark 4.1.2: the naive cubic running-time estimate. If the division count `λ` of the
Euclidean sequence on `(a, b)` is `O(ℓ)` and the per-division cost model `c` is `O(ℓ ^ 2)`, then
the naive total `ℓ ↦ λ * c ℓ` is `O(ℓ ^ 3)`. -/
theorem naiveTime_isBigO {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) (c : ℕ → ℝ)
    (hcount :
      (fun _ : ℕ ↦ ((seqOfPos hb hab).stepCount : ℝ)) =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ)))
    (hcost : c =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2)) :
    NaiveTimeBound (naiveTime c hb hab) :=
  sorry

/-- Remark 4.1.2 (2): the cubic estimate with the division count instantiated by the concrete
logarithmic bound `λ ≤ logb φ b + 1` of Theorem 4.1.1 for fixed `1 < b ≤ a`. Since `λ` is then
bounded by a constant (depending on `b`), it is `O(ℓ)` and together with a cost model
`c = O(ℓ ^ 2)` the naive total is `O(ℓ ^ 3)`. -/
theorem naiveTime_isBigO_logb {a b : ℕ} (hb : 1 < b) (hab : b ≤ a) (c : ℕ → ℝ)
    (hcost : c =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2)) :
    NaiveTimeBound (naiveTime c (Nat.zero_lt_of_lt hb) hab) :=
  sorry


open ANTLocal.IntRAM in
/-- The coarse uniform cubic bound for the actual gcd output. -/
theorem euclid_naive_cubic_bound :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (ℓ a b : ℕ), b ≤ a → bitLength a ≤ ℓ → bitLength b ≤ ℓ →
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(Nat.gcd a b : ℤ)] (K * (ℓ : ℝ) ^ 3) C d := by
  sorry

end EuclidSequence
