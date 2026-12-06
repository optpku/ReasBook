/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic

/-!
# Exercise 8.6.3: a sum of squares identity for real weights summing to `1`

The source (printed as Exercise 8.36 in §8.6 "Balls and bins") states that if
`α_1, …, α_m` are real numbers that sum to `1`, then

  `0 ≤ 1 / (∑_{s=1}^m (α_s − 1/m)^2) = ∑_{s=1}^m α_s^2 − 1/m`

and in particular `∑_{s=1}^m α_s^2 ≥ 1/m`.

Both displayed quantities agree with the mean-centred second moment
`∑_{s} (α_s − 1/m)^2 = ∑_{s} α_s^2 − 1/m`; the source states this identity through its
reciprocal form `1 / (…) = ∑_{s} α_s^2 − 1/m`, which additionally asks for the reciprocal
to be well defined. The presentation below uses the equivalent non-reciprocal identity
together with the hypothesis `∑ α_s = 1`, which avoids carrying the extra side condition
that the denominator is nonzero while keeping exactly the same mathematical content.

The general layer is stated for an arbitrary finite index set `s : Finset ι` and a function
`x : ι → ℝ`, with `1/m` read as `(s.card : ℝ)⁻¹`; the source's concrete case is the special
case of `s = Finset.univ` over a finite index type with `Fintype.card ι = m`.
-/

open scoped BigOperators

public section

/-- Exercise 8.6.3 (i). Let `α_s`, `s ∈ s`, be real numbers indexed by a finite set `s`
whose sum is `1`, i.e. `∑ i ∈ s, α i = 1` (the source's `α_1, …, α_m` with `∑ α_s = 1`).
Then the mean-centred second moment is the second moment above `1/m`:
`∑ i ∈ s, (α i − (s.card : ℝ)⁻¹)^2 = ∑ i ∈ s, α i^2 − (s.card : ℝ)⁻¹`, which is the
non-reciprocal form of the source identity `1 / (∑_s (α_s − 1/m)^2) = ∑_s α_s^2 − 1/m`. -/
theorem sum_sq_sub_mean_eq_sum_sq_sub_mean_sq {ι : Type u} (s : Finset ι) (x : ι → ℝ)
    (hx : ∑ i ∈ s, x i = 1) :
    ∑ i ∈ s, (x i - (s.card : ℝ)⁻¹)^2 = ∑ i ∈ s, x i^2 - (s.card : ℝ)⁻¹ := sorry

/-- Exercise 8.6.3 (ii). Let `α_s`, `s ∈ s`, be real numbers indexed by a nonempty finite
set `s` whose sum is `1`, i.e. `∑ i ∈ s, α i = 1`. Then, as in the source's "in particular"
clause, `∑ i ∈ s, α i^2 ≥ 1/m`, written here as `(s.card : ℝ)⁻¹ ≤ ∑ i ∈ s, α i^2`. -/
theorem sum_sq_ge_inv_card_of_sum_eq_one {ι : Type u} (s : Finset ι) (h₀ : 0 < s.card)
    (x : ι → ℝ) (hx : ∑ i ∈ s, x i = 1) :
    (s.card : ℝ)⁻¹ ≤ ∑ i ∈ s, x i^2 := sorry

/-- Exercise 8.6.3 (i), nonnegativity clause. For any real numbers `α_s`, `s ∈ s`, indexed by
a finite set `s`, the mean-centred second moment is nonnegative:
`0 ≤ ∑ i ∈ s, (α i − (s.card : ℝ)⁻¹)^2`. This is the unconditional half of the source's
`0 ≤ 1 / (∑_s (α_s − 1/m)^2) = …`; no hypothesis on `∑ α_s` is needed. -/
theorem sum_sq_sub_mean_nonneg {ι : Type u} (s : Finset ι) (x : ι → ℝ) :
    0 ≤ ∑ i ∈ s, (x i - (s.card : ℝ)⁻¹)^2 := sorry

/-- Exercise 8.6.3, companion nonnegativity. For any real numbers `α_s`, `s ∈ s`, indexed by a
finite set `s`, the second moment is nonnegative: `0 ≤ ∑ i ∈ s, α i^2`. This is the companion
step that turns the mean-centred identity into the source's bound `∑_s α_s^2 ≥ 1/m`. -/
theorem sum_sq_nonneg {ι : Type u} (s : Finset ι) (x : ι → ℝ) :
    0 ≤ ∑ i ∈ s, x i^2 := sorry

end

-- Exercise 8.6.3 canonical reuse: the mean-square bound behind clause (ii) is the canonical
-- `sum_div_card_sq_le_sum_sq_div_card` specialized to a nonzero finite index set together
-- with `∑ x = 1`, and the expansion `∑ (x − c)^2 = ∑ x^2 − 2c ∑ x + card · c^2` is built from
-- `Finset.sum_sub_distrib`, `Finset.sum_mul` and `Finset.sum_const`; the two nonnegativity
-- companions are `Finset.sum_nonneg` and the pointwise square bound `sq_nonneg`. These owners are
-- more general than the source display (arbitrary finite index sets and arbitrary scalar `c`), so
-- they are exposed here only for reuse rather than re-declared.
#check @sum_div_card_sq_le_sum_sq_div_card
#check @sq_sum_le_card_mul_sum_sq
#check @Finset.sum_sub_distrib
#check @Finset.sum_nonneg
#check @sq_nonneg
