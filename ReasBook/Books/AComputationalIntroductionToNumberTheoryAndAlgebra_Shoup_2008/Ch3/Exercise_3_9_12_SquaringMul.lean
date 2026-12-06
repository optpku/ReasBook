/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_2
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Int.Log

/-
# Reducing integer multiplication to squaring

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 88.





The source hypothesis is the *squared-input* law: the algorithm receives an input and returns its
square, costing at most `S` at the input's length. The owner `SquaredInputOracle S` stores exactly
this data: the squaring operation on `ℤ` with the value law `square z = z * z`, the concrete
`S`-unit cost `squareCost z`, and the cost law `squareCost z ≤ S (Int.bitLength z)`.

The reduction squares the sum `a + b` and the difference `a - b` of two `ℓ`-bit integers; these have
length at most `ℓ + 1` (`sum_bitLength_le`, `sub_bitLength_le`), and
`a * b = ((a + b) ^ 2 - (a - b) ^ 2) / 4`. The worst-case cost is the explicit deterministic data
`mulFromSquaresStepCount S ℓ = 2 * S (ℓ + 1)`. The shift `ℓ + 1` is *not* free: well-behavedness
gives monotonicity on the positive integers (`WellBehavedComplexity.monotoneOn_pos`), so for a
bounded pair `x` in `BoundedInputs ℓ` the reduction (which works in isolation on any pair of
integers, independently of `S`) costs at most `2 * S (ℓ + 1) = mulFromSquaresStepCount S ℓ`.
Well-behavedness does *not* by itself give the asymptotic shift
`(fun n ↦ S (n + 1)) =O[atTop] S`, so the `=O[atTop]` companions receive it as the explicit
hypothesis `hshift`; they then absorb the
shift together with the constant factor `2` through `Asymptotics.isBigO_const_mul_self`. The
bridge carrying the estimate from operands of length `ℓ` to operands of length `ℓ + 1` is
`mulFromSquaresComposedCost_isBigO`.

The older `SquaringOracle` relation-cost model was unsatisfiable as a source hypothesis and is not
used by the labeled entries.
-/

open Filter Asymptotics

public section

namespace Ch3.Exercise_3_9_12_SquaringMul

/-- A squaring algorithm with the squared-input cost law of source Exercise 3.52: a squaring
operation `square : ℤ → ℤ` on arbitrary integers with the value law `square z = z * z`, a concrete
`S`-unit cost `squareCost z` at the input `z`, and the source's running-time hypothesis
`squareCost z ≤ S (Int.bitLength z)`, i.e. squaring an `ℓ`-bit integer costs at most `S ℓ`. The
complexity function `S` is an explicit parameter; the algorithm's observable data and its cost law
live in this structure rather than behind an existence witness. -/
structure SquaredInputOracle (S : ℕ → ℝ) where
  /-- The squaring operation computed by the algorithm. -/
  square : ℤ → ℤ
  /-- The algorithm's `S`-unit cost at the integer input `z`. -/
  squareCost : ℤ → ℝ
  /-- The squaring operation really computes squares: `square z = z * z`. -/
  square_spec : ∀ z : ℤ, square z = z * z
  /-- The source's running-time hypothesis: squaring the input `z` costs at most `S` at the bit
  length of `z`, `squareCost z ≤ S (Int.bitLength z)`. -/
  cost_le : ∀ z : ℤ, squareCost z ≤ S (Int.bitLength z)

/-- Companion constructor for `SquaredInputOracle` from the source's data: the squaring operation
with its value law, the concrete per-input cost, and the squared-input cost law. -/
def SquaredInputOracle.ofData (S : ℕ → ℝ) (square : ℤ → ℤ) (squareCost : ℤ → ℝ)
    (square_spec : ∀ z : ℤ, square z = z * z)
    (cost_le : ∀ z : ℤ, squareCost z ≤ S (Int.bitLength z)) : SquaredInputOracle S where
  square := square
  squareCost := squareCost
  square_spec := square_spec
  cost_le := cost_le

/-- The squaring oracle's operation really computes squares: `O.square z = z * z` for every integer
`z`, the value law of the source's squaring algorithm. -/
theorem SquaredInputOracle.square_eq_mul (S : ℕ → ℝ) (O : SquaredInputOracle S) (z : ℤ) :
    O.square z = z * z :=
  sorry

/-- The source's running-time hypothesis on the oracle, read at the input length:
`O.squareCost z ≤ S (Int.bitLength z)` for every integer `z`. -/
theorem SquaredInputOracle.squareCost_le (S : ℕ → ℝ) (O : SquaredInputOracle S) (z : ℤ) :
    O.squareCost z ≤ S (Int.bitLength z) :=
  sorry

/-- The sum of two integers has bit length at most one more than the larger bit length:
`Int.bitLength (a + b) ≤ max (Int.bitLength a) (Int.bitLength b) + 1`. -/
theorem sum_bitLength_le (a b : ℤ) :
    Int.bitLength (a + b) ≤ max (Int.bitLength a) (Int.bitLength b) + 1 :=
  sorry

/-- The difference of two integers has bit length at most one more than the larger bit length:
`Int.bitLength (a - b) ≤ max (Int.bitLength a) (Int.bitLength b) + 1`. -/
theorem sub_bitLength_le (a b : ℤ) :
    Int.bitLength (a - b) ≤ max (Int.bitLength a) (Int.bitLength b) + 1 :=
  sorry

/-- The source's prime data: a pair of arbitrary integers whose bit lengths are both at most `ℓ`,
i.e. "two integers of length at most `ℓ`". The two length obligations are stored as data, so that a
consumer of the reduction cannot forget the acting length hypothesis; `ofData` constructs a value
from a pair and its two length proofs. -/
structure BoundedInputs (ℓ : ℕ) where
  /-- The first factor of the product to be computed. -/
  left : ℤ
  /-- The second factor of the product to be computed. -/
  right : ℤ
  /-- The first factor has bit length at most `ℓ`. -/
  left_length : Int.bitLength left ≤ ℓ
  /-- The second factor has bit length at most `ℓ`. -/
  right_length : Int.bitLength right ≤ ℓ

/-- Companion constructor for `BoundedInputs` from a pair of integers and the source's length
hypotheses `Int.bitLength left ≤ ℓ` and `Int.bitLength right ≤ ℓ`. -/
def BoundedInputs.ofData (ℓ : ℕ) (left right : ℤ) (left_length : Int.bitLength left ≤ ℓ)
    (right_length : Int.bitLength right ≤ ℓ) : BoundedInputs ℓ where
  left := left
  right := right
  left_length := left_length
  right_length := right_length

/-- The realizer of the source's reduction over a squared-input oracle: the product `a * b` is
computed as `(O.square (a + b) - O.square (a - b)) / 4` from two squarings, of the sum `a + b` and
the difference `a - b`. This is concrete computational data, not an existence witness. -/
def productViaSquares (S : ℕ → ℝ) (O : SquaredInputOracle S) (a b : ℤ) : ℤ :=
  (O.square (a + b) - O.square (a - b)) / 4

/-- The algebraic value law of the reduction: `productViaSquares S O a b = a * b` for arbitrary
integers `a`, `b`, i.e. `4 * (a * b) = (a + b) ^ 2 - (a - b) ^ 2`, with the two squares read off the
oracle's value law `O.square z = z * z`. -/
theorem productViaSquares_eq_mul (S : ℕ → ℝ) (O : SquaredInputOracle S) (a b : ℤ) :
    productViaSquares S O a b = a * b :=
  sorry

/-- The concrete cost, in `S`-units, of the reduction at the inputs `a`, `b`: the squarings of the
sum `a + b` and of the difference `a - b` are charged at their input values through the
squared-input cost law; combining the two squares is free. This is the reduction's actual cost. -/
noncomputable def mulFromSquaresCost (S : ℕ → ℝ) (O : SquaredInputOracle S) (a b : ℤ) : ℝ :=
  O.squareCost (a + b) + O.squareCost (a - b)

/-- The worst-case cost of the reduction as a function of the operand length `ℓ`: two squarings at
the shifted length `ℓ + 1`, where the sum and the difference of two `ℓ`-bit inputs live. This is
the concrete non-`Prop` cost data used for the `=O[atTop]` estimate and the pointwise bound. -/
noncomputable def mulFromSquaresStepCount (S : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (2 : ℝ) * S (ℓ + 1)

/-- The pointwise cost bound for the reduction: for integers `a`, `b` of bit length at most `ℓ`,
the reduction's concrete cost `mulFromSquaresCost S O a b` is at most the worst-case cost at the
shifted length, `mulFromSquaresStepCount S ℓ = 2 * S (ℓ + 1)`. The operands `a + b` and
`a - b` have length at most `ℓ + 1` by `sum_bitLength_le` and `sub_bitLength_le`; for well-behaved
`S` and the side condition `S 0 ≤ S 1`, monotonicity on the positive integers
(`WellBehavedComplexity.monotoneOn_pos`) gives `S` at those operands' lengths at most `S (ℓ + 1)`,
and each squaring is charged through `SquaredInputOracle.squareCost_le`. -/
theorem mulFromSquaresCost_le (S : ℕ → ℝ) (O : SquaredInputOracle S) {a b : ℤ} {ℓ : ℕ}
    (hS : WellBehavedComplexity.WellBehaved S) (hS0 : S 0 ≤ S 1)
    (ha : Int.bitLength a ≤ ℓ) (hb : Int.bitLength b ≤ ℓ) :
    mulFromSquaresCost S O a b ≤ mulFromSquaresStepCount S ℓ :=
  sorry

/-- The pointwise cost bound stated over the bundled source hypothesis `BoundedInputs ℓ`: for a
bounded pair `x` of integers of bit length at most `ℓ`, the reduction's concrete cost is at most
`mulFromSquaresStepCount S ℓ = 2 * S (ℓ + 1)`. -/
theorem mulFromSquaresCost_boundedInputs_le (S : ℕ → ℝ) (O : SquaredInputOracle S) (ℓ : ℕ)
    (hS : WellBehavedComplexity.WellBehaved S) (hS0 : S 0 ≤ S 1) (x : BoundedInputs ℓ) :
    mulFromSquaresCost S O x.left x.right ≤ mulFromSquaresStepCount S ℓ :=
  sorry

/-- The worst-case cost of the reduction is `=O[Filter.atTop] S` when the asymptotic shift
hypothesis `hshift : (fun n ↦ S (n + 1)) =O[Filter.atTop] S` holds:
`mulFromSquaresStepCount S ℓ = 2 * S (ℓ + 1)`, and the constant factor `2` is absorbed by
`Asymptotics.isBigO_const_mul_self`. Well-behavedness alone does not provide the shift hypothesis,
so it is passed explicitly. -/
theorem mulFromSquaresStepCount_isBigO (S : ℕ → ℝ)
    (hshift : (fun n : ℕ ↦ S (n + 1)) =O[Filter.atTop] S) :
    (fun ℓ : ℕ ↦ mulFromSquaresStepCount S ℓ) =O[Filter.atTop] S :=
  sorry

/-- The estimate `O (S (ℓ))` transports to operands of length `ℓ + 1`: given the worst-case
estimate `hcost : (fun ℓ ↦ mulFromSquaresStepCount S ℓ) =O[Filter.atTop] S` and the shift
hypothesis `hshift : (fun n ↦ S (n + 1)) =O[Filter.atTop] S`, the worst-case cost at length `ℓ + 1`,
`mulFromSquaresStepCount S (ℓ + 1) = 2 * S ((ℓ + 1) + 1)`, is also `=O[Filter.atTop] S`: `hshift`
composed with the constant factor `2` via `Asymptotics.isBigO_const_mul_self`, then with `hcost`. -/
theorem mulFromSquaresComposedCost_isBigO (S : ℕ → ℝ)
    (hcost : (fun ℓ : ℕ ↦ mulFromSquaresStepCount S ℓ) =O[Filter.atTop] S)
    (hshift : (fun n : ℕ ↦ S (n + 1)) =O[Filter.atTop] S) :
    (fun ℓ : ℕ ↦ mulFromSquaresStepCount S (ℓ + 1)) =O[Filter.atTop] S :=
  sorry

end Ch3.Exercise_3_9_12_SquaringMul
