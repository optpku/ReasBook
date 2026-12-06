/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Repeated squaring modulo `n` (source §10.2, Remark 10.1.5)

The source's test of `α ∈ Lₙ` runs in time `O(len(n)^3)` "using a repeated-squaring algorithm".
This module owns the concrete algorithm behind that claim: the square-and-multiply exponentiation
in the commutative monoid `ZMod n` (so that `powModBySquaring a e = a ^ e`, the source's
`α^(n-1)`), its exact `ZMod n` multiplication count `powModBySquaringSteps`, the alternate
binary-digit recurrence `powModBySquaringBinarySteps` that scans the bits of the exponent from the
most significant one, and bounds for that count in terms of the bit length `Nat.size e` of the
exponent. Since the test uses the exponent `n - 1`, whose bit length is at most `Nat.size n` (the
source's `len(n)`), these bounds are the linear-in-`len(n)` multiplication counts behind the cubic
bit-operation cost. The value and count laws are `Prop`-valued and deferred.
-/

public section

namespace Ch10

/-- The source's repeated-squaring algorithm: compute `a ^ e` in `ZMod n` by squaring the base and
halving the exponent, multiplying the running result only on odd exponents. This is the concrete
computation underlying the test `α^(n-1) = 1` for `α ∈ Lₙ`. -/
def powModBySquaring {n : ℕ} (a : ZMod n) : ℕ → ZMod n
  | 0 => 1
  | e + 1 =>
    if (e + 1) % 2 = 0 then
      powModBySquaring (a * a) ((e + 1) / 2)
    else
      a * powModBySquaring (a * a) ((e + 1) / 2)

/-- The exact number of `ZMod n` multiplications performed by `powModBySquaring a e`: one square
per halving step, plus one extra multiply on odd exponents. -/
def powModBySquaringSteps : ℕ → ℕ
  | 0 => 0
  | e + 1 =>
    (if (e + 1) % 2 = 0 then 0 else 1) + 1 + powModBySquaringSteps ((e + 1) / 2)

/-- The same repeated-squaring algorithm driven directly by the binary digits of the exponent: the
`b`-bit representation `e = Σ i < b, 2^(b-1-i) * εᵢ` (`εᵢ ∈ {0, 1}`) is scanned from the most
significant digit, squaring once per remaining digit and multiplying by `a` for a `1` digit. -/
def powModBySquaringBinary {n : ℕ} (a : ZMod n) (bits : List Bool) : ZMod n :=
  bits.foldl (fun r b ↦ if b then r * r * a else r * r) 1

/-- The `ZMod n` multiplication count of `powModBySquaringBinary`: two per `1` digit and one per `0`
digit. -/
def powModBySquaringBinarySteps (bits : List Bool) : ℕ :=
  bits.foldl (fun r b ↦ r + (if b then 2 else 1)) 0

/-- Correctness of the repeated-squaring computation: it agrees with monoid exponentiation,
`powModBySquaring a e = a ^ e`. Instantiating `e = n - 1` gives the source's test value
`α^(n-1)`. -/
theorem powModBySquaring_eq_pow {n : ℕ} (a : ZMod n) (e : ℕ) :
    powModBySquaring a e = a ^ e :=
  sorry

/-- The binary-digit recurrence performs at most two multiplications per digit. -/
theorem powModBySquaringBinarySteps_le_two_mul_length (bits : List Bool) :
    powModBySquaringBinarySteps bits ≤ 2 * bits.length :=
  sorry

/-- The source's `α^(n-1)` operation count: with the exponent `n - 1` having at most `len(n)`
binary digits, the repeated-squaring algorithm uses at most `2 * len(n)` multiplications. -/
theorem powModBySquaringSteps_le_two_mul_size (n : ℕ) :
    powModBySquaringSteps (n - 1) ≤ 2 * Nat.size n :=
  sorry

/-- The binary-digit recurrence yields the linear-in-`len(n)` multiplication count for the source's
modular exponentiation: at most `4 * Nat.size n` multiplications. -/
theorem powModBySquaringSteps_le_linear (n : ℕ) :
    powModBySquaringSteps (n - 1) ≤ 4 * Nat.size n :=
  sorry

/-- The value of a binary-digit scan over `xs ++ ys` factors through the scan of its prefix `xs`. -/
theorem powModBySquaringBinary_append {n : ℕ} (a : ZMod n) (xs ys : List Bool) :
    powModBySquaringBinary a (xs ++ ys) =
      powModBySquaringBinary (powModBySquaringBinary a xs) ys :=
  sorry

/-- The multiplication count of a concatenation of digit lists adds up. -/
theorem powModBySquaringBinarySteps_append (xs ys : List Bool) :
    powModBySquaringBinarySteps (xs ++ ys) =
      powModBySquaringBinarySteps xs + powModBySquaringBinarySteps ys :=
  sorry

end Ch10

end
