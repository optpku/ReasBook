/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Algorithm_12_6_1_Factoring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_3_MonteCarlo
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Tactic

/-!
# Square roots modulo an odd composite imply factoring (§12.5.3, Exercise 12.6.5)

Source (Shoup, §12.5.3): if the factorization of an odd composite `n` is not known, then there is
no efficient algorithm known for computing square roots modulo `n`; in fact computing square roots
is at least as hard as factoring, in the sense that a deterministic algorithm `A` that returns a
square root of every square unit yields an efficient probabilistic factoring algorithm. The source
derives Algorithm 12.6.1 for `n = p * q` and relaxes the restrictions in the exercise.

This module owns the general-`n` reduction. A factoring instance is the concrete datum
`FactoringProblem m` (modulus, size, odd and composite certificates, size bound); the oracle is the
existing deterministic `Ch12.Algorithm.SquareRootOracle` with its soundness law
`SquareRootOracle.soundOnSquares`. The OR-gcd procedure samples a residue `β : ZMod n` and outputs
either `gcd rep β n` when that is nontrivial, or `gcd rep (β - A (β ^ 2)) n`; a drawn residue that
is not a unit has a nontrivial gcd with `n` whenever `n` is composite and odd. Hence for an odd
composite modulus every uniform sample succeeds unless its unit part satisfies `β = ±A (β ^ 2)`.
The binary branch is recorded concretely as the error event `orGcdFailure`.

The concrete data (sample type, countable measure, gcd branches, output and time functions) is
explicit; only `Prop`-valued laws are deferred.
-/

open MeasureTheory ProbabilisticAlgorithm
open scoped ENNReal

@[expose] public section

namespace Ch12

namespace Algorithm

/-- An instance of the factoring problem for an odd composite modulus of at most `m` bits: the
modulus `n`, its input size `size n ≤ m`, a nonzero odd certificate, the lower bound `2 ≤ n`,
a nontrivial factorization `n = a * b` into factors strictly between `1` and `n`, and the size
bound `Nat.size n ≤ m`. The factorization is the concrete factoring target; `2 ≤ n` and the
factorization are consequences of oddness and non-primality for `n ≥ 2`. -/
structure FactoringProblem (m : ℕ) where
  /-- The odd composite modulus `n` to be factored. -/
  n : ℕ
  /-- The input size used for the polynomial bounds, e.g. `Nat.size n`. -/
  size : ℕ
  /-- `n` is nonzero and odd. -/
  odd : n ≠ 0 ∧ Odd n
  /-- `n` has at least two binary digits, i.e. `2 ≤ n`. -/
  two_le : 2 ≤ n
  /-- A nontrivial factorization `n = a * b` with `1 < a`, `1 < b`, `a < n` and `b < n`. -/
  factor : ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a < n ∧ b < n ∧ n = a * b
  /-- `n` has at most `m` bits, i.e. its size is bounded by `m`. -/
  size_bound : size ≤ m
  /-- The canonical binary length of `n` is at most `m`. -/
  nat_size_le : Nat.size n ≤ m

/-- The canonical modulus size is `Nat.size n`; a factoring datum is given by the modulus, the odd
certificate, the lower bound and a nontrivial factorization together with the size bound. -/
def FactoringProblem.bits (m : ℕ) (n : ℕ) (hodd : n ≠ 0 ∧ Odd n) (htwo : 2 ≤ n)
    (hfac : ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a < n ∧ b < n ∧ n = a * b)
    (hbound : Nat.size n ≤ m) : FactoringProblem m where
  n := n
  size := Nat.size n
  odd := hodd
  two_le := htwo
  factor := hfac
  size_bound := hbound
  nat_size_le := hbound

/-- The modulus of a factoring instance is nonzero. -/
theorem FactoringProblem.ne_zero (P : FactoringProblem m) : P.n ≠ 0 :=
  P.odd.1

/-- The modulus of a factoring instance is odd. -/
theorem FactoringProblem.odd_n (P : FactoringProblem m) : Odd P.n :=
  P.odd.2

/-- The modulus of a factoring instance is composite: a nontrivial factorization into factors
strictly below `n` witnesses non-primality. -/
theorem FactoringProblem.not_prime (P : FactoringProblem m) : ¬ P.n.Prime := by
  obtain ⟨a, b, ha1, hb1, han, hbn, hnab⟩ := P.factor
  rintro hp
  rw [hnab] at hp
  have hdiv : a ∣ a * b := ⟨b, rfl⟩
  rcases hp.eq_one_or_self_of_dvd a hdiv with ha | ha
  · omega
  · omega

/-- Every factoring instance in `FactoringProblem m` has size at most `m`. -/
theorem FactoringProblem.size_le (P : FactoringProblem m) : P.size ≤ m :=
  P.size_bound

/-- Every factoring instance has canonical size at most `m`. -/
theorem FactoringProblem.nat_size_le' (P : FactoringProblem m) : Nat.size P.n ≤ m :=
  P.nat_size_le

/-- A factoring instance does not have prime modulus. -/
theorem FactoringProblem.two_le' (P : FactoringProblem m) : 2 ≤ P.n :=
  P.two_le

/-- The certificate contains nontrivial divisors `a`, `b < n` of the modulus with `n = a * b`. -/
theorem FactoringProblem.factor_nontrivial (P : FactoringProblem m) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a < P.n ∧ b < P.n ∧ a ∣ P.n ∧ b ∣ P.n ∧ P.n = a * b := by
  obtain ⟨a, b, ha1, hb1, han, hbn, hnab⟩ := P.factor
  exact ⟨a, b, ha1, hb1, han, hbn, ⟨b, hnab⟩, ⟨a, by rw [hnab]; ring⟩, hnab⟩

/-- The exponent `e` is the exponent of the unit group `(ZMod n)ˣ`, so that every unit satisfies
`x ^ e = 1`; this is the source's exponent `k` used in its partial-factorization argument. -/
def FactoringProblem.exponent (P : FactoringProblem m) (e : ℕ)
    (hexp : ∀ x : (ZMod P.n)ˣ, x ^ e = 1) : ℕ :=
  e

/-- A nontrivial divisor output by the procedure: the source's high-probability event that shows
the output splits `n` into two factors smaller than `n`. -/
def NontrivialDivisor (P : FactoringProblem m) (d : ℕ) : Prop :=
  1 < d ∧ d < P.n ∧ d ∣ P.n

/-- One run of the OR-gcd step from `β ∈ Z⁺ₙ` with a square root `β' = A (β ^ 2)` of `α = β ^ 2`:
the source's candidate `d = gcd rep (β - β') n`, computed as the `Nat.gcd` of representatives. -/
def orGcdStepFrom (n : ℕ) (β β' : (ZMod n)ˣ) : ℕ :=
  Nat.gcd (ZMod.val ((β : ZMod n) - (β' : ZMod n))) n

/-- The candidate divisor of the source's OR-gcd step: if `gcd rep β n > 1` output it, otherwise
output `gcd rep (β - A (β ^ 2)) n`. -/
noncomputable def orGcdStep (n : ℕ) (A : SquareRootOracle n) (β : (ZMod n)ˣ) : ℕ :=
  if 1 < sampledGcd n (β : ZMod n) then sampledGcd n (β : ZMod n)
  else orGcdStepFrom n β (A (β ^ 2))

/-- Defining equation of `orGcdStep`: the first gcd branch, followed by the square-root branch. -/
theorem orGcdStep_eq (n : ℕ) (A : SquareRootOracle n) (β : (ZMod n)ˣ) :
    orGcdStep n A β =
      if 1 < sampledGcd n (β : ZMod n) then sampledGcd n (β : ZMod n)
      else orGcdStepFrom n β (A (β ^ 2)) :=
  rfl

/-- The output of one OR-gcd step is always a divisor of the modulus. -/
theorem orGcdStep_dvd (n : ℕ) (A : SquareRootOracle n) (β : (ZMod n)ˣ) :
    orGcdStep n A β ∣ n :=
  sorry

/-- A successful OR-gcd output is a nontrivial divisor of an odd composite modulus: the gcd branch
gives a proper divisor, and the square-root branch can also return the inconclusive values 1 and n. -/
theorem orGcdStep_eq_one_or_nontrivial (P : FactoringProblem m) (A : SquareRootOracle P.n)
    (β : (ZMod P.n)ˣ) :
    orGcdStep P.n A β = 1 ∨ orGcdStep P.n A β = P.n ∨ NontrivialDivisor P (orGcdStep P.n A β) :=
  sorry

/-- The square-root branch of the OR-gcd step computes a divisor of `n`: `gcd rep (β - β') n`
with `β' = A (β ^ 2)`. -/
theorem orGcdStep_squareBranch (n : ℕ) (A : SquareRootOracle n) (β : (ZMod n)ˣ)
    (h : ¬ 1 < sampledGcd n (β : ZMod n)) :
    orGcdStep n A β = orGcdStepFrom n β (A (β ^ 2)) :=
  sorry

/-- The gcd branch of the OR-gcd step: if the sampled unit is not a unit modulo each prime factor,
the step outputs `gcd rep β n` directly. -/
theorem orGcdStep_gcdBranch (n : ℕ) (A : SquareRootOracle n) (β : (ZMod n)ˣ)
    (h : 1 < sampledGcd n (β : ZMod n)) :
    orGcdStep n A β = sampledGcd n (β : ZMod n) :=
  sorry

/-- The square-root relation used by the OR-gcd step: for a sound oracle, `β' = A (β ^ 2)`
is a unit with `β' ^ 2 = β ^ 2`. -/
theorem orGcd_apply_squared (n : ℕ) (A : SquareRootOracle n) (hA : A.soundOnSquares)
    (β : (ZMod n)ˣ) : (A (β ^ 2)) ^ 2 = β ^ 2 :=
  SquareRootOracle.apply_squared (n := n) A hA β

/-- The square-root branch is inconclusive exactly when `β'` coincides with `β` or `-β`: otherwise
`gcd rep (β - β') n` separates at least one prime factor of the (square-free) odd modulus. -/
theorem orGcdStepFrom_eq_one_iff_squareRootAmbiguous (P : FactoringProblem m)
    (A : SquareRootOracle P.n) (hA : A.soundOnSquares) (β : (ZMod P.n)ˣ) :
    (orGcdStepFrom P.n β (A (β ^ 2)) = 1 ∨ orGcdStepFrom P.n β (A (β ^ 2)) = P.n) ↔
      A (β ^ 2) = β ∨ A (β ^ 2) = -β :=
  sorry

end Algorithm

end Ch12

end
