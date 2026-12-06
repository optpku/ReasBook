/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_2_1_Trace

set_option autoImplicit false

/-!
# Algorithm 4.2.1 (Shoup §4.2): the extended Euclidean algorithm

Source. On input integers `a ≥ b ≥ 0`, compute integers `d`, `s`, `t` with `d = gcd(a, b)` and
`a * s + b * t = d`, as follows: initialize `r ← a`, `r' ← b`, `s ← 1`, `s' ← 0`, `t ← 0`,
`t' ← 1`; while `r' ≠ 0` do `q ← ⌊r / r'⌋`, `r'' ← r mod r'` and
`(r, s, t, r', s', t') ← (r', s', t', r'', s - s' * q, t - t' * q)`; finally output `d ← r`,
`s`, `t`.

The trace of this loop, with its six registers, quotient and remainder columns, and iteration
count, is the bundled structure `EuclidSequence.ExtendedEuclidTrace` in
`Ch4/Algorithm_4_2_1_Trace.lean`; `ExtendedEuclidTrace.canonical` is its concrete construction
from the computable register recursion. Here the algorithm's two correctness claims are recorded
separately as labeled clauses on the canonical trace.

Statements only: every theorem-like proof body is `:= sorry`.
-/

@[expose] public section

namespace EuclidSequence

/-- Algorithm 4.2.1 (1): the output `d ← r` of the extended Euclidean algorithm on input
integers `a ≥ b ≥ 0` (represented as `a b : ℕ` with `b ≤ a`) is the gcd of the inputs. -/
theorem extendedEuclid_output_gcd {a b : ℕ} (hab : b ≤ a) [hd : Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    (ExtendedEuclidTrace.canonical a b hab hz).output = (Nat.gcd a b : ℤ) :=
  sorry

/-- Algorithm 4.2.1 (2): the coefficients `s`, `t` output by the extended Euclidean algorithm on
input integers `a ≥ b ≥ 0` satisfy `a * s + b * t = d`, where `d` is the output `d ← r`. -/
theorem extendedEuclid_bezout {a b : ℕ} (hab : b ≤ a) [hd : Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    (a : ℤ) * (ExtendedEuclidTrace.canonical a b hab hz).outS +
      (b : ℤ) * (ExtendedEuclidTrace.canonical a b hab hz).outT =
    (ExtendedEuclidTrace.canonical a b hab hz).output :=
  sorry

end EuclidSequence
