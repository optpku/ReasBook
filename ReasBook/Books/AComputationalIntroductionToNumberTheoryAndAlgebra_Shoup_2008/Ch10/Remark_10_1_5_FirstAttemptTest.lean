/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5_PolynomialTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_5_RepeatedSquaring

/-!
# The first-attempt membership test for `Lₙ` and its cost (source §10.2, Remark 10.1.5)

The source tests `α ∈ Lₙ` by computing `α^(n-1)` with a repeated-squaring algorithm. This module
owns the concrete Boolean test `fermatFirstAttemptTestRun` on residues of `ZMod n` and its
input-size-indexed bit-operation cost `fermatFirstAttemptTestCost`, together with the binary-digit
version `fermatFirstAttemptTestBinaryCost` that computes the same test from the `len(n)` binary
digits of `n - 1`.

Each `ZMod n` multiplication is charged `len(n)^2` bit operations, the source's `O(len(n)^2)`
bound, and the test performs `powModBySquaringSteps (n - 1) ≤ 2 * len(n)` multiplications (the
binary digits of the exponent `n - 1` scanned once), so its total cost is
`len(n)^2 · O(len(n)) = O(len(n)^3)`. The correctness, cost unfolding and polynomial-time facts are
`Prop`-valued and deferred.
-/

public section

namespace Ch10

/-- The first attempt at testing `α ∈ Lₙ`: reject `α = 0`, otherwise compare the repeated-squaring
value `α^(n-1)` with `1`. The dependent branch keeps both directions in the same residue type. -/
def fermatFirstAttemptTestRun (n : ℕ) (a : ZMod n) : Bool :=
  if a = 0 then false
  else
    match n with
    | 0 => true
    | _ + 1 => decide (powModBySquaring a (n - 1) = 1)

/-- The cost in bit operations of the first-attempt test on a modulus `n` presented at input
size `s ≥ len(n) = Nat.size n`: `len(n)^2` bit operations per `ZMod n` multiplication (a uniform
`O(len(n)^2)` bound, normalized to coefficient `1`), times the `powModBySquaringSteps (n - 1)` — at
most `2 * len(n)` — multiplications of the repeated-squaring test. The value is `0` off the valid
input-size range. -/
def fermatFirstAttemptTestCost (n s : ℕ) : ℕ :=
  if Nat.size n ≤ s then Nat.size n ^ 2 * powModBySquaringSteps (n - 1) else 0

/-- The same test cost computed from the binary digits of the exponent `n - 1`: the digit scan cost
`powModBySquaringBinarySteps` (at most two multiplications per digit) times the `len(n)^2` bit
operations charged for each multiplication. -/
def fermatFirstAttemptTestBinaryCost (n : ℕ) (digits : List Bool) : ℕ :=
  Nat.size n ^ 2 * powModBySquaringBinarySteps digits

/-- Specification of the concrete test: `fermatFirstAttemptTestRun n a` returns `true` exactly for
the residues `a ≠ 0` with `a^(n-1) = 1`. -/
theorem fermatFirstAttemptTestRun_iff (n : ℕ) (a : ZMod n) :
    fermatFirstAttemptTestRun n a = true ↔ a ≠ 0 ∧ powModBySquaring a (n - 1) = 1 :=
  sorry

/-- The concrete cost at any admissible input size `s ≥ len(n) = Nat.size n`. -/
theorem fermatFirstAttemptTestCost_of_le {n s : ℕ} (hs : Nat.size n ≤ s) :
    fermatFirstAttemptTestCost n s = Nat.size n ^ 2 * powModBySquaringSteps (n - 1) :=
  sorry

/-- The source's `O(len(n)^3)` cost at the true input size `len(n) = Nat.size n`: using at most
`2 * len(n)` multiplications at `len(n)^2` bit operations each, the test costs at most
`2 * len(n)^3` bit operations. -/
theorem fermatFirstAttemptTestCost_cubic_in_modulusSize (n : ℕ) :
    fermatFirstAttemptTestCost n (Nat.size n) ≤ 2 * Nat.size n ^ 3 :=
  sorry

/-- The cost is bounded by `2 * s ^ 3` on every admissible input size `s ≥ len(n)`, the form used
to conclude polynomial time. -/
theorem fermatFirstAttemptTestCost_le_cubic {n s : ℕ} (hs : Nat.size n ≤ s) :
    fermatFirstAttemptTestCost n s ≤ 2 * s ^ 3 :=
  sorry

/-- The binary-digit version of the test also runs in `O(len(n)^3)`: a `b`-digit scan with
`b ≤ len(n)` uses at most `2 * b ≤ 2 * len(n)` multiplications, hence at most `2 * len(n)^3` bit
operations. -/
theorem fermatFirstAttemptTestBinaryCost_le_cubic {n b : ℕ} (hb : b ≤ Nat.size n) :
    fermatFirstAttemptTestBinaryCost n (List.replicate b false) ≤ 2 * Nat.size n ^ 3 :=
  sorry

/-- The first-attempt test on a modulus `n` presented at input size `s` runs in polynomial time in
`s` once `s ≥ len(n)`; the cost is identically `0` below that range. -/
theorem fermatFirstAttemptTestCost_polynomialTime (n : ℕ) :
    Ch3.IsPolynomialTime (fermatFirstAttemptTestCost n) :=
  sorry

end Ch10

end
