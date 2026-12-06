/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size

/-!
# Perfect powers of integers and their least base

This module is the reusable foundation for `Ch3/Exercise_3_7_22.lean` (source Exercise 3.31). The
source defines an integer `n > 1` to be a *perfect power* when `n = a ^ b` for some integers
`a > 1` and `b > 1`, and asks for an efficient algorithm that decides this and, when it holds,
returns `a, b` with `a > 1`, `b > 1`, `a ^ b = n`, and `a` as small as possible.

The chapter carries the source's `len` as `Nat.size`, the bit length, and the exercise's running
time `O (ℓ ^ 3 * len ℓ)` refers to `ℓ := len n`. The positive integer `n` is modelled as `n : ℕ`
with the nondegenerate hypothesis `1 < n`, which is faithful because `n > 1` forces `a ≥ 2` and
hence `b ≤ log₂ n = Nat.log2 n`.

The primitive non-`Prop` data owners here are:

- `perfectPowerExponentRange n`, the finite exponent range `{2, …, Nat.log2 n}` that the source's
  search over `b` scans (a legal range because `a > 1` forces `a ≥ 2`, so `2 ^ b ≤ a ^ b = n`);
- `isPerfectPowerExponent n b`, the decidable per-exponent test `(Nat.nthRoot b n) ^ b = n`, i.e.
  whether `b` is an exponent of `n` (the source's per-candidate test `⌊n ^ (1 / b)⌋ ^ b = n`
  realized with mathlib's `Nat.nthRoot`);
- `maxPerfectPowerExponent n`, the largest exponent `b` for which the test succeeds, defaulting to
  `1` when `n` is not a perfect power (the source searches for the least base `a`, which is the base
  of the *largest* exponent);
- `leastPerfectPowerBase n`, the least base `a` with `a ^ b = n` for some `b > 1`, realized as
  `Nat.nthRoot (maxPerfectPowerExponent n) n`.

These are deterministic functions of `n` and depend on no proof obligation; their correctness
properties are stated in the source-facing target file.
-/

open Finset

@[expose] public section

namespace Nat

/-- The exponent range scanned by the source's algorithm: `{2, 3, …, Nat.log2 n}`. The upper end is
`Nat.log2 n = ⌊log₂ n⌋` because any exponent `b` of `n = a ^ b` with `a > 1` satisfies `a ≥ 2` and
hence `2 ^ b ≤ a ^ b = n`, so `b ≤ log₂ n`. -/
def perfectPowerExponentRange (n : ℕ) : Finset ℕ :=
  Finset.Icc 2 (Nat.log2 n)

/-- The decidable per-exponent test of the source's algorithm: `b` is an exponent of `n` when the
integer `⌊n ^ (1 / b)⌋`, here `Nat.nthRoot b n`, satisfies `(Nat.nthRoot b n) ^ b = n`. This is the
source's test `a := ⌊n ^ (1 / b)⌋; if a ^ b = n then output`. It is a decidable `Bool`-valued
computation, not a proof obligation. -/
def isPerfectPowerExponent (n b : ℕ) : Bool :=
  (Nat.nthRoot b n) ^ b == n

/-- The largest exponent `b` of `n`, scanned over `perfectPowerExponentRange n`; it defaults to `1`
when `n` is not a perfect power. The source asks for the base `a` to be as small as possible, and
the least such base is `n ^ (1 / b)` for the largest exponent `b`. -/
def maxPerfectPowerExponent (n : ℕ) : ℕ :=
  max 1 ((perfectPowerExponentRange n).sup fun b => if isPerfectPowerExponent n b then b else 0)

/-- The base `a` returned by the source's algorithm: the smallest base `a > 1` with `a ^ b = n` for
some `b > 1`, realized as `Nat.nthRoot (maxPerfectPowerExponent n) n`. For a non-perfect-power `n`
the fallback exponent is `1`, so this returns `n` itself. -/
def leastPerfectPowerBase (n : ℕ) : ℕ :=
  Nat.nthRoot (maxPerfectPowerExponent n) n

/-- The step count of the source's algorithm, as a deterministic non-`Prop` datum: for each
exponent `b` in the scanned range `perfectPowerExponentRange n` it performs the `b`-th-root
computation `Nat.nthRoot b n` (the previous exercise's `⌊n ^ (1 / b)⌋`) together with one
`b`-fold exponentiation `(Nat.nthRoot b n) ^ b` to compare against `n`. The product
`b * Nat.size n` counts the single-digit multiplications of that exponentiation, and the sum is
finite because the range has `Nat.log2 n + 1 = O (ℓ)` elements. -/
def perfectPowerSearchSteps (n : ℕ) : ℕ :=
  (perfectPowerExponentRange n).sum fun b => b * n.size


end Nat

end
