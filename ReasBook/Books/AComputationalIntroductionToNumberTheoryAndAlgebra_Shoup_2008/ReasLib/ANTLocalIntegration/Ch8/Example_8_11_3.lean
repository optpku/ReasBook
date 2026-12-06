/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# A probability distribution with inverse-cube masses on the positive integers

The series `∑_{k = 1}^{∞} 1 / k ^ 3` converges to some positive real number `c` (it is
`(riemannZeta 3).re`, with `1 < 3`). Hence the masses `1 / (c * k ^ 3)` on the positive integers `ℕ+`
sum to one, and they define a probability distribution on `ℕ+`.

The named positive number is `cubeMassNormalizer`, and the bundled law is the mathlib
probability mass function `CubeLaw : PMF ℕ+`, obtained from `PMF.normalize` applied to the
nonnegative mass `fun k : ℕ+ ↦ (k : ℝ≥0∞)⁻¹ ^ 3`. Its point mass `CubeLaw k` is
`1 / (c * k ^ 3)`, and its series over `ℕ+` sums to `1`.
-/

open scoped BigOperators ENNReal

@[expose] public section

namespace Ch8.Example_8_11_3

/-- The source constant `c`: the sum of the series `∑_{k = 1}^{∞} 1 / k ^ 3` over the positive
integers, stated as a real number. -/
noncomputable def cubeMassNormalizer : ℝ := ∑' k : ℕ+, 1 / (k : ℝ) ^ 3

/-- The nonnegative total mass `∑' k : ℕ+, (k : ℝ≥0∞)⁻¹ ^ 3` used to normalize the inverse-cube
weights into a probability mass function. -/
noncomputable def cubeNormalizer : ℝ≥0∞ := ∑' k : ℕ+, (k : ℝ≥0∞)⁻¹ ^ 3

/-- The source series `∑_{k = 1}^{∞} 1 / k ^ 3` converges: the real `p`-series at exponent `3`,
restricted to the positive integers `ℕ+`. -/
theorem cubeMassReal_summable : Summable (fun k : ℕ+ ↦ 1 / (k : ℝ) ^ 3) := sorry

/-- The nonnegative inverse-cube total mass used by `PMF.normalize` is the `ℝ≥0∞` image of the
real source series `∑_{k = 1}^{∞} 1 / k ^ 3`. -/
theorem cubeMass_normalizer_eq_ofReal_tsum :
    (∑' k : ℕ+, (k : ℝ≥0∞)⁻¹ ^ 3) = ENNReal.ofReal (∑' k : ℕ+, 1 / (k : ℝ) ^ 3) := sorry

/-- The source constant `c` is positive, since the series of positive terms `1 / k ^ 3` over the
positive integers has positive sum; it follows from `cubeMass_normalizer_eq_ofReal_tsum` together with the
finiteness of the mass series. -/
theorem cubeMassNormalizer_pos : 0 < cubeMassNormalizer := sorry

/-- The real source constant `c` is the real part of the complex Riemann zeta value
`riemannZeta 3`, which is real since `1 < 3`. -/
theorem cubeMassNormalizer_eq_riemannZeta :
    cubeMassNormalizer = (riemannZeta (3 : ℂ)).re := sorry

/-- The inverse-cube mass series over `ℕ+` is nonzero, so it can serve as the denominator of a
`PMF.normalize`. -/
theorem cubeMass_tsum_ne_zero : (∑' k : ℕ+, (k : ℝ≥0∞)⁻¹ ^ 3) ≠ 0 := sorry

/-- The inverse-cube mass series over `ℕ+` is finite, by `p`-series summability at exponent `3`. -/
theorem cubeMass_tsum_ne_top : (∑' k : ℕ+, (k : ℝ≥0∞)⁻¹ ^ 3) ≠ ∞ := sorry

/-- The nonnegative normalizer `cubeNormalizer` is the real source constant `c`, viewed in `ℝ≥0∞`
through its explicit nonnegativity. -/
theorem cubeNormalizer_eq_tsum :
    cubeNormalizer = ENNReal.ofReal (∑' k : ℕ+, 1 / (k : ℝ) ^ 3) := sorry

/-- The nonnegative normalizer `cubeNormalizer` and the real source constant `cubeMassNormalizer`
are the same number, viewed in their two codomains. -/
theorem cubeNormalizer_toReal : cubeNormalizer.toReal = cubeMassNormalizer := sorry

/-- Example 8.11.3. The probability distribution on the positive integers `ℕ+` that associates
with each `k ≥ 1` the probability `1 / (c * k ^ 3)`, where `c := ∑_{k = 1}^{∞} 1 / k ^ 3`. It is
the canonical mathlib normalization `PMF.normalize` of the nonnegative inverse-cube mass
`k ↦ (k : ℝ≥0∞)⁻¹ ^ 3`. -/
noncomputable def CubeLaw : PMF ℕ+ :=
  PMF.normalize (fun k : ℕ+ ↦ (k : ℝ≥0∞)⁻¹ ^ 3) cubeMass_tsum_ne_zero cubeMass_tsum_ne_top

/-- The point mass of `CubeLaw` at `k : ℕ+`, natively in `ℝ≥0∞`, is the normalized inverse cube
`(k : ℝ≥0∞)⁻¹ ^ 3 * (∑' j : ℕ+, (j : ℝ≥0∞)⁻¹ ^ 3)⁻¹`. -/
theorem CubeLaw_apply (k : ℕ+) :
    CubeLaw k = (k : ℝ≥0∞)⁻¹ ^ 3 * cubeNormalizer⁻¹ := sorry

/-- The real-valued point mass of `CubeLaw` at `k : ℕ+`, stated in terms of the nonnegative
normalizer actually used to build the law, is the source probability `1 / (c * k ^ 3)` with
`c := cubeNormalizer.toReal`. -/
theorem CubeLaw_apply_real_normalizer (k : ℕ+) :
    (CubeLaw k).toReal =
      1 / ((∑' j : ℕ+, (j : ℝ≥0∞)⁻¹ ^ 3).toReal * (k : ℝ) ^ 3) := sorry

/-- The real-valued point mass of `CubeLaw` at `k : ℕ+` is the source probability
`1 / (c * k ^ 3)`, with `c := cubeMassNormalizer`. -/
theorem CubeLaw_apply_real (k : ℕ+) :
    (CubeLaw k).toReal = 1 / (cubeMassNormalizer * (k : ℝ) ^ 3) := sorry

/-- The real-valued point mass of `CubeLaw` at `k : ℕ+`, written directly with the source series
`∑_{j ≥ 1} 1 / j ^ 3`, is `1 / ((∑' j : ℕ+, 1 / (j : ℝ) ^ 3) * k ^ 3)`. -/
theorem CubeLaw_apply_real_tsum (k : ℕ+) :
    (CubeLaw k).toReal =
      1 / ((∑' j : ℕ+, 1 / (j : ℝ) ^ 3) * (k : ℝ) ^ 3) := sorry

/-- Normalization of the bundled law `CubeLaw` in `ℝ≥0∞`: the probabilities over `ℕ+` sum to one. -/
theorem CubeLaw_hasSum : HasSum (fun k : ℕ+ ↦ CubeLaw k) 1 := sorry

/-- The source total-mass identity over the positive integers: the real series
`∑_{k ≥ 1} 1 / (c * k ^ 3)` converges to `1`. -/
theorem CubeLaw_hasSum_real :
    HasSum (fun k : ℕ+ ↦ 1 / (cubeMassNormalizer * (k : ℝ) ^ 3)) 1 := sorry

/-- The source total-mass identity written with the source series `c := ∑' j : ℕ+, 1 / (j : ℝ) ^ 3`:
the real series `∑_{k ≥ 1} 1 / (c * k ^ 3)` converges to `1`. -/
theorem CubeLaw_hasSum_real_tsum :
    HasSum (fun k : ℕ+ ↦ 1 / ((∑' j : ℕ+, 1 / (j : ℝ) ^ 3) * (k : ℝ) ^ 3)) 1 := sorry

/-- The total mass of `CubeLaw` is one. -/
theorem CubeLaw_tsum_eq_one : ∑' k : ℕ+, CubeLaw k = 1 := sorry

/-- Every positive integer has positive mass under `CubeLaw`, so that the support of `CubeLaw` is
all of `ℕ+`. -/
theorem CubeLaw_mem_support (k : ℕ+) : k ∈ CubeLaw.support := sorry

end Ch8.Example_8_11_3
