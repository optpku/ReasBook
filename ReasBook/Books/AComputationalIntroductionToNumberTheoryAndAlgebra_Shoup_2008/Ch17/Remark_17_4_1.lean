/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Lagrange
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_4_1
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

open Polynomial
open Filter Asymptotics

universe u v

/-!
# Remark 17.4.1 (source §17.5 "Polynomial interpolation"): interpolation costs `O(k^2)`

Shoup §17.5, in the paragraph *Polynomial interpolation* following Theorem 17.7, recalls that for
`f_i = X - x_i` and `g_i = y_i` the polynomial Chinese remainder theorem reduces to Lagrange
interpolation, so that

> "given distinct elements `x_1, …, x_k ∈ F`, along with elements `y_1, …, y_k ∈ F`, we can compute
> the unique polynomial `g ∈ F[X]` of degree less than `k` such that `g(x_i) = y_i`
> (`i = 1, …, k`), using `O(k^2)` operations in `F`."

The source's cost is a count of field operations for one explicitly written procedure: the Lagrange
sum `g = ∑_i y_i · ∏_{j ≠ i} (X - x_j) / ∏_{j ≠ i} (x_i - x_j)` of Theorem 7.15. This file makes
that procedure concrete.

* `lagrange k x y` is the Lagrange sum written as the polynomial
  `∑ i, C (lagrangeCoeff k x y i) * lagrangeNodePoly k x i` with
  `lagrangeCoeff k x y i = y i / ∏_{j ≠ i} (x i - x j)` and
  `lagrangeNodePoly k x i = ∏_{j ≠ i} (X - C (x j))`, built only from field addition,
  multiplication and inversion of the basis denominators; the node polynomials are precomputed
  once and no proof data enters the definition.
* `lagrangeEvalCount` and `lagrangeStepCount` are the running field-operation counts of that
  schedule: `k * (2 * k - 1)` operations to build the `k` products `∏_{j ≠ i} (X - C (x j))` once
  each (`k - 1` subtractions and `k - 1` polynomial multiplications per product), then `k * (k + 1)`
  for the coefficient denominators, divisions and scalar-by-polynomial multiplications, followed by
  `k - 1` additions to accumulate the sum. The schedule in `lagrange` consumes these precomputed
  node polynomials.
* The labeled theorem `interpolation_bigO` states the source's full claim: the schedule is the
  canonical interpolant, it is the unique polynomial of degree less than `k` taking the values
  `y i` at injective nodes, and its running count `fun k ↦ lagrangeStepCount k` is
  `=O[atTop] (k ↦ k^2)`. Companions `lagrangeStepCount_isBigO` (general normed field `𝕜`) and
  `lagrangeStepCount_le` (explicit bound `3 * (k + 1) ^ 2`) support the cost clause.

The source's correctness and uniqueness clauses ("the unique polynomial `g` of degree less than `k`
with `g(x_i) = y_i`") are not re-owned: they are mathlib's `Lagrange.interpolate`,
`Lagrange.eval_interpolate_at_node`, `Lagrange.degree_interpolate_lt` and
`Lagrange.eq_interpolate_iff`, and the companions `lagrange_eq_interpolate`,
`eval_lagrange`, `degree_lagrange` and `eq_lagrange_iff` transfer them to the concrete schedule.

## Translation

* The source's `x_1, …, x_k` and `y_1, …, y_k` are functions `x y : Fin k → F`; distinctness is
  the hypothesis `Set.InjOn x Set.univ` (`hx`), kept explicit — it is needed for correctness, not
  for the operation count.
* `O(k^2)` is the chapter's `=O[atTop]` idiom over a ground normed field `𝕜`, as in
  `Ch4.Remark_4_8_4_Cost` and `Ch17.Example_17_7_1_Costs`; the source-facing statement
  `interpolation_bigO` specializes `𝕜 = ℝ`.
* The cost is measured in operations in `F` only, as the source says: the counted quantity is the
  explicit field-operation count `lagrangeStepCount`, with no hypothesized per-operation cost.
-/

public section

variable {F : Type u} [Field F]

/-- The source's node polynomial `∏_{j ≠ i} (X - C (x j))` of the `i`-th Lagrange basis term,
built with `k - 1` subtractions `X - C (x j)` and `k - 1` multiplications. -/
noncomputable def lagrangeNodePoly (k : ℕ) (x : Fin k → F) (i : Fin k) : F[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (x j))

/-- The `i`-th Lagrange coefficient `y i / ∏_{j ≠ i} (x i - x j)`: the denominator needs `k - 1`
subtractions and `k - 1` multiplications, the coefficient one more division and multiplication. -/
def lagrangeCoeff (k : ℕ) (x y : Fin k → F) (i : Fin k) : F :=
  y i / ∏ j ∈ Finset.univ.erase i, (x i - x j)

/-- The concrete Lagrange interpolation schedule of source Remark 17.4.1: for `k` nodes `x i` and
values `y i` (`i : Fin k`), precompute the node polynomials `lagrangeNodePoly k x i` once each, then
form the polynomial `∑ i, C (lagrangeCoeff k x y i) * lagrangeNodePoly k x i`, i.e. the source's
Lagrange sum with the basis denominators carried out as field divisions. Every datum is explicit
`F`-valued arithmetic; the definition hides no proof obligation and the node products are not
recomputed inside the summands. -/
noncomputable def lagrange (k : ℕ) (x y : Fin k → F) : F[X] :=
  ∑ i, C (lagrangeCoeff k x y i) * lagrangeNodePoly k x i

/-- The node polynomial of the `i`-th term of `lagrange` vanishes at every other node of an
injective node family: `lagrangeNodePoly k x i` evaluates to `0` at `x j` for `j ≠ i`. This is the
vanishing property the Lagrange schedule uses for its correctness at the nodes. -/
theorem eval_lagrangeNodePoly_of_ne {k : ℕ} {x : Fin k → F} (hx : Set.InjOn x Set.univ)
    {i j : Fin k} (hij : j ≠ i) : (lagrangeNodePoly k x i).eval (x j) = 0 :=
  sorry

/-- The `i`-th Lagrange coefficient `lagrangeCoeff k x y i` is `y i` divided by the product of the
node differences `x i - x j` (`j ≠ i`): for an injective node family that product is nonzero, so
multiplying the coefficient by it recovers `y i`. -/
theorem lagrangeCoeff_mul_prod {k : ℕ} {x y : Fin k → F} (hx : Set.InjOn x Set.univ)
    (i : Fin k) :
    lagrangeCoeff k x y i * ∏ j ∈ Finset.univ.erase i, (x i - x j) = y i :=
  sorry

/-- The running field-operation count of the stated schedule for precomputing the `k` node
polynomials `∏_{j ≠ i} (X - C (x j))` of `lagrangeNodePoly` once each: `k - 1` subtractions and
`k - 1` polynomial multiplications per node, hence `k * (2 * k - 1)` operations in total. -/
def lagrangeEvalCount (k : ℕ) : ℕ :=
  k * (2 * k - 1)

/-- The running field-operation count of the Lagrange schedule `lagrange`, accumulated as the sum
of the precomputed node-polynomial cost `lagrangeEvalCount k = k * (2 * k - 1)`, a per-summand
budget `k * (k + 1)` covering the coefficient denominator products, the divisions and the
scalar-by-polynomial multiplications, and the `k - 1` additions that accumulate the sum. -/
def lagrangeStepCount (k : ℕ) : ℕ :=
  lagrangeEvalCount k + k * (k + 1) + (k - 1)

/-- The running operation count `lagrangeStepCount` of the Lagrange schedule is bounded by
`3 * (k + 1) ^ 2`, hence grows at most quadratically as the source's cost clause asserts. -/
theorem lagrangeStepCount_le (k : ℕ) : lagrangeStepCount k ≤ 3 * (k + 1) ^ 2 :=
  sorry

/-- The quadratic cost bound for the concrete Lagrange schedule count: for any normed field `𝕜`,
`lagrangeStepCount` is `O(k^2)`. This is a pure operation-count claim and needs no injectivity
hypothesis on the nodes. -/
theorem lagrangeStepCount_isBigO (𝕜 : Type v) [NormedField 𝕜] :
    (fun k : ℕ ↦ (lagrangeStepCount k : 𝕜)) =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2) :=
  sorry

/-- Bridge to mathlib: the concrete Lagrange schedule `lagrange k x y` is the canonical interpolant
`Lagrange.interpolate Finset.univ x y`. -/
theorem lagrange_eq_interpolate (k : ℕ) (x y : Fin k → F) :
    lagrange k x y = Lagrange.interpolate Finset.univ x y :=
  sorry

/-- Correctness of the source's clause `g(x_i) = y_i`: at a node `x i` of an injective node family
`x`, the Lagrange schedule `lagrange k x y` evaluates to `y i`. -/
theorem eval_lagrange (k : ℕ) (x y : Fin k → F) (hx : Set.InjOn x Set.univ) (i : Fin k) :
    (lagrange k x y).eval (x i) = y i :=
  sorry

/-- The degree clause of the source: the Lagrange schedule has degree less than the number `k` of
nodes, for an injective node family `x` (mathlib's `Lagrange.degree_interpolate_lt` covers `k = 0`,
where the sum is the zero polynomial). -/
theorem degree_lagrange (k : ℕ) (x y : Fin k → F) (hx : Set.InjOn x Set.univ) :
    (lagrange k x y).degree < (k : WithBot ℕ) :=
  sorry

/-- Uniqueness of the source's interpolant, transferred to the concrete schedule: a polynomial `g`
of degree less than `k` taking the values `y i` at the nodes `x i` of an injective node family is
exactly `lagrange k x y`. -/
theorem eq_lagrange_iff (k : ℕ) (x y : Fin k → F) (hx : Set.InjOn x Set.univ) (g : F[X]) :
    (g.degree < (k : WithBot ℕ) ∧ ∀ i, g.eval (x i) = y i) ↔ g = lagrange k x y :=
  sorry

/-- Remark 17.4.1: given distinct elements `x_1, …, x_k ∈ F` and values `y_1, …, y_k ∈ F`, the
unique polynomial `g ∈ F[X]` of degree less than `k` with `g(x_i) = y_i` can be computed using
`O(k^2)` operations in `F`.

The computation is the explicit Lagrange schedule `lagrange k x y`, whose running field-operation
count is `lagrangeStepCount k`, and this count is `O(k^2)` in the size `k` of the data. The stated
claim therefore combines: the schedule agrees with mathlib's canonical interpolant, it has degree
less than `k` and takes the values `y i` at distinct nodes, and any polynomial of degree less than
`k` with those values is exactly the schedule (uniqueness, `eq_lagrange_iff`). -/
alias interpolation_actual_quadratic_bound := ANTLocal.Ch17.interpolation_algorithm

theorem interpolation_bigO :
    (fun k : ℕ ↦ (lagrangeStepCount k : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2) ∧
      (∀ k (x y : Fin k → F), lagrange k x y = Lagrange.interpolate Finset.univ x y) ∧
      (∀ (k : ℕ) (x y : Fin k → F), Set.InjOn x Set.univ →
        (lagrange k x y).degree < (k : WithBot ℕ) ∧ (∀ i, (lagrange k x y).eval (x i) = y i) ∧
          (∀ g : F[X], g.degree < (k : WithBot ℕ) ∧ (∀ i, g.eval (x i) = y i) →
            g = lagrange k x y)) :=
  sorry

-- Canonical anchors underlying the source's interpolation clauses: existence, degree bound and
-- uniqueness of the interpolant, which this file reuses rather than re-owns.
#check Lagrange.interpolate
#check Lagrange.interpolate_eq_sum
#check Lagrange.eval_interpolate_at_node
#check Lagrange.degree_interpolate_lt
#check Lagrange.eq_interpolate_iff
#check Asymptotics.IsBigO

end
