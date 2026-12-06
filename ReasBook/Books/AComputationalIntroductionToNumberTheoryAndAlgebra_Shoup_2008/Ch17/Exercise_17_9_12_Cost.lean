/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_12_FFT
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

open Filter Asymptotics
open scoped Topology

/-!
# Cost owner for Exercise 17.23 (repo label Exercise 17.9.12)

The source's second half argues that the FFT product of two length-`≤ ℓ` polynomials performs
`O(ℓ · len(ℓ))` additions/subtractions in `R`, `O(ℓ · len(ℓ))` multiplications by powers of `ω`,
and `O(ℓ)` other multiplications. Here `len` is the chapter's bit length `Nat.size`, which
dominates the transform depth: under `2ℓ ≤ 2ⁿ < 4ℓ`, every possible `n` is at most `size ℓ`.

The operation counts are `ℕ`-valued data defined from the recursive schedule `FFT.recFFT` of
`Ch17/Exercise_17_9_12_FFT.lean`, and depend only on the transform depth `m` (the input length
is `2^m`). `recFFT` is a base case at `m = 0` together with, at each stage `m + 1`, two
half-size recursive transforms followed by `2^m` recombinations, one addition, one subtraction,
and one multiplication `βᵢ · ωⁱ` per output index:

* `addCount (m + 1) = 2 * addCount m + 2^m` and `subCount (m + 1) = 2 * subCount m + 2^m`
  (with `addCount 0 = subCount 0 = 0`);
* `omegaMulCount (m + 1) = 2 * omegaMulCount m + 2^m` (with `omegaMulCount 0 = 0`), under
  the explicit convention that the recombination product at every index counts, including the
  index where `ωⁱ = 1`. Excluding that one product per stage would subtract `2^m - 1` per
  stage; the stated asymptotics are unchanged either way.

The pipeline applies this recursion twice to the padded inputs and once to the pointwise
product, so the recursion counts are tripled. The other multiplications are counted from the
actual pipeline: `2^m` pointwise products `αᵢβᵢ`, plus `scalingCount m` scalings by `2_R`
(and `2_R^{-1}`) inside the single scaled inverse transform (`scalingCount` is defined by the
recurrence `scalingCount (m + 1) = scalingCount m + 2^m`, so
`otherMulCount m = 2^m + scalingCount m`, equal to `2^m + m * 2^(m-1)` for `m ≥ 1` and to `1`
for `m = 0`).

Under the padding `2ℓ ≤ 2ⁿ < 4ℓ` the transform length `2ⁿ` is `Θ(ℓ)` and `n ≤ size ℓ`, so all
three totals are bounded by a constant multiple of `ℓ · len(ℓ)`, while `otherMulCount n` is
bounded by `6ℓ` there (using `n ≥ 1`, supplied by the diagonal filter). The asymptotic
certificates are stated in the chapter's `=O[atTop]` idiom over `ℝ`
(`Ch4.Remark_4_8_4_Cost`, specialized here to `ℝ`).
-/

public section

namespace FFT

/-- The explicit right-hand side of the source's `O(ℓ · len(ℓ))`: `ℓ * Nat.size ℓ`, with
`Nat.size` the chapter's `len` (bit length). Deterministic `ℕ`-valued data. -/
def prodCostScale (ℓ : ℕ) : ℕ :=
  ℓ * Nat.size ℓ

/-- Defining equation of the cost scale: `prodCostScale ℓ = ℓ * len(ℓ)`. -/
theorem prodCostScale_def (ℓ : ℕ) : prodCostScale ℓ = ℓ * Nat.size ℓ :=
  sorry

/-- The addition count of one recursive FFT schedule: `addCount m` is the number of additions
performed by `recFFT m ω hω a`: `addCount 0 = 0` at the base case, and at every stage `m + 1`,
after the two recursive half-transforms, one addition is performed for each of the `2^m` output
indices, so `addCount (m + 1) = 2 * addCount m + 2^m`. The companion `add_sub_bigO` states the
total for the pipeline's three transforms. -/
def addCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * addCount m + 2 ^ m

/-- The recurrence of the addition count: `addCount 0 = 0` and
`addCount (m + 1) = 2 * addCount m + 2^m`. -/
theorem addCount_zero : addCount 0 = 0 :=
  sorry

/-- The recurrence of the addition count at stage `m + 1`. -/
theorem addCount_succ (m : ℕ) : addCount (m + 1) = 2 * addCount m + 2 ^ m :=
  sorry

/-- The addition count is bounded by the transform length: `addCount m ≤ m * 2^m`. -/
theorem addCount_le (m : ℕ) : addCount m ≤ m * 2 ^ m :=
  sorry

/-- The subtraction count of one recursive FFT schedule: `subCount m` is the number of
subtractions performed by `recFFT m ω hω a`: `subCount 0 = 0`, and at every stage `m + 1`,
after the two recursive half-transforms, one subtraction is performed for each of the `2^m`
output indices, so `subCount (m + 1) = 2 * subCount m + 2^m`. The companion `add_sub_bigO`
states the total for the pipeline's three transforms. -/
def subCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * subCount m + 2 ^ m

/-- The recurrence of the subtraction count: `subCount 0 = 0` and
`subCount (m + 1) = 2 * subCount m + 2^m`. -/
theorem subCount_zero : subCount 0 = 0 :=
  sorry

/-- The recurrence of the subtraction count at stage `m + 1`. -/
theorem subCount_succ (m : ℕ) : subCount (m + 1) = 2 * subCount m + 2 ^ m :=
  sorry

/-- The subtraction count is bounded by the transform length: `subCount m ≤ m * 2^m`. -/
theorem subCount_le (m : ℕ) : subCount m ≤ m * 2 ^ m :=
  sorry

/-- The `ω`-power multiplication count of one recursive FFT schedule, under the convention that
every recombination product `βᵢ · ωⁱ` counts as a multiplication, including the last index where
`ωⁱ = 1`. At stage `m + 1`, after the two recursive half-transforms, the `2^m` recombinants
each use one such multiplication, so `omegaMulCount 0 = 0` and
`omegaMulCount (m + 1) = 2 * omegaMulCount m + 2^m`. The companion `omega_mul_bigO` states the
total for the pipeline's three transforms. -/
def omegaMulCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * omegaMulCount m + 2 ^ m

/-- The recurrence of the `ω`-power multiplication count: `omegaMulCount 0 = 0` and
`omegaMulCount (m + 1) = 2 * omegaMulCount m + 2^m`. -/
theorem omegaMulCount_zero : omegaMulCount 0 = 0 :=
  sorry

/-- The recurrence of the `ω`-power multiplication count at stage `m + 1`. -/
theorem omegaMulCount_succ (m : ℕ) :
    omegaMulCount (m + 1) = 2 * omegaMulCount m + 2 ^ m :=
  sorry

/-- The `ω`-power multiplication count is bounded by the transform length:
`omegaMulCount m ≤ m * 2^m`. -/
theorem omegaMulCount_le (m : ℕ) : omegaMulCount m ≤ m * 2 ^ m :=
  sorry

/-- The number of scaling multiplications by `2_R` (and `2_R^{-1}`) inside one scaled inverse
transform of depth `m`: stage `m + 1` scales `2^m` entries, so `scalingCount 0 = 0` and
`scalingCount (m + 1) = scalingCount m + 2^m`. -/
def scalingCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => scalingCount m + 2 ^ m

/-- The recurrence of the scaling count: `scalingCount (m + 1) = scalingCount m + 2^m`. -/
theorem scalingCount_succ (m : ℕ) : scalingCount (m + 1) = scalingCount m + 2 ^ m :=
  sorry

/-- The scaling count is strictly below the transform length: `scalingCount m < 2^m` for
`m ≥ 1`; in particular `m * 2^(m-1)` equals it there, while `scalingCount 0 = 0` (so no
`2^(m-1)` term is needed to state the uniform inequality). -/
theorem scalingCount_lt (m : ℕ) (hm : 1 ≤ m) : scalingCount m < 2 ^ m :=
  sorry

/-- The other multiplications of the full pipeline: the `2^m` pointwise products `αᵢβᵢ` and the
`scalingCount m` scalings by powers of `2_R` across the stages of the one scaled inverse
transform, i.e. `2^m + scalingCount m`. Explicit `ℕ`-valued data derived from the pipeline,
independent of the polynomial length `ℓ`. -/
def otherMulCount (m : ℕ) : ℕ :=
  2 ^ m + scalingCount m

/-- Defining equation of the other-multiplication count: `otherMulCount m = 2^m + scalingCount m`. -/
theorem otherMulCount_def (m : ℕ) : otherMulCount m = 2 ^ m + scalingCount m :=
  sorry

/-- Decomposition of the other-multiplication count into the `2^m` pointwise products and the
`scalingCount m` scalings of the inverse transform. -/
theorem otherMulCount_split (m : ℕ) :
    otherMulCount m = 2 ^ m + scalingCount m :=
  sorry

/-- For `m ≥ 1` the other-multiplication count is at most `(m + 2) * 2^(m-1)`, the bound used
for `O(ℓ)` under `2ℓ ≤ 2ⁿ < 4ℓ`. -/
theorem otherMulCount_le (m : ℕ) (hm : 1 ≤ m) :
    otherMulCount m ≤ (m + 2) * 2 ^ (m - 1) :=
  sorry

/-- The other multiplications are bounded by a constant times `ℓ` along the padded diagonal
`2ℓ ≤ 2ⁿ < 4ℓ`: `(n + 2) * 2^(n-1) ≤ 12ℓ · len(ℓ)` for `n ≥ 1`, and the diagonal filter
`atTop` only keeps `n ≥ 1`. -/
theorem otherMulCount_le_scale :
    (fun p : ℕ × ℕ ↦ if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
        (otherMulCount p.2 : ℝ) else 0) ≤ᶠ[atTop]
      (fun p : ℕ × ℕ ↦ (6 * (prodCostScale p.1 : ℝ))) :=
  sorry

/-- The other multiplications of the FFT product are `O(ℓ)` under the source's padding
`2ℓ ≤ 2ⁿ < 4ℓ`: the `2ⁿ` pointwise products and the inverse-transform scalings satisfy
`otherMulCount n ≤ (n + 2) * 2^(n-1) ≤ 6ℓ` for the padding range with `n ≥ 1`. -/
theorem otherMulCount_bigO :
    (fun p : ℕ × ℕ ↦ if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
        (otherMulCount p.2 : ℝ) else 0) =O[atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) :=
  sorry

/-- The total operation count of the whole FFT product: three recursive transforms
(`recFFT n` applied twice to the padded inputs and once to the pointwise product), together
with the pointwise products and inverse-transform scalings. -/
def operationsCount (n : ℕ) : ℕ :=
  3 * addCount n + 3 * subCount n + 3 * omegaMulCount n + otherMulCount n

/-- Defining equation of the total operation count. -/
theorem operationsCount_def (n : ℕ) :
    operationsCount n =
      3 * addCount n + 3 * subCount n + 3 * omegaMulCount n + otherMulCount n :=
  sorry

/-- The additions and subtractions of the whole FFT product are `O(ℓ · len(ℓ))` under the
source's padding `2ℓ ≤ 2ⁿ < 4ℓ`: since `addCount n, subCount n ≤ n * 2ⁿ` and `n ≤ 2 · Nat.size ℓ`,
we have `3 * (addCount n + subCount n) ≤ 24ℓ · len(ℓ)`. -/
theorem add_sub_bigO :
    (fun p : ℕ × ℕ ↦ if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
        (((3 * (addCount p.2 + subCount p.2) : ℕ)) : ℝ) else 0) =O[atTop]
      (fun p : ℕ × ℕ ↦ (prodCostScale p.1 : ℝ)) :=
  sorry

/-- The multiplications by powers of `ω` in the whole FFT product are `O(ℓ · len(ℓ))` under
the source's padding `2ℓ ≤ 2ⁿ < 4ℓ`: `3 * omegaMulCount n ≤ 3 * n * 2ⁿ ≤ 12ℓ · len(ℓ)`. -/
theorem omega_mul_bigO :
    (fun p : ℕ × ℕ ↦ if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
        ((3 * omegaMulCount p.2 : ℕ) : ℝ) else 0) =O[atTop]
      (fun p : ℕ × ℕ ↦ (prodCostScale p.1 : ℝ)) :=
  sorry

/-- The other multiplications of the FFT product (the `2ⁿ` pointwise products and the
inverse-transform scalings) are `O(ℓ)` along the padded diagonal `2ℓ ≤ 2ⁿ < 4ℓ`, since
`(n + 2) * 2^(n-1) ≤ 6ℓ` there. -/
theorem other_mul_bigO :
    (fun p : ℕ × ℕ ↦ if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
        (otherMulCount p.2 : ℝ) else 0) =O[atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) :=
  sorry

/-- The FFT operation count `operationsCount n = 3 * addCount n + 3 * subCount n +
3 * omegaMulCount n + otherMulCount n` (two forward FFTs, pointwise products, and the inverse
FFT) is `O(ℓ · len(ℓ))` under the source's padding `2ℓ ≤ 2ⁿ < 4ℓ`. -/
theorem total_operations_bigO :
    (fun p : ℕ × ℕ ↦ if 2 * p.1 ≤ 2 ^ p.2 ∧ 2 ^ p.2 < 4 * p.1 then
        (operationsCount p.2 : ℝ) else 0) =O[atTop]
      (fun p : ℕ × ℕ ↦ (prodCostScale p.1 : ℝ)) :=
  sorry

end FFT

end
