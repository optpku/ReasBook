/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_2_1

set_option autoImplicit false

/-!
# Remark 4.2.1: the extended Euclidean scheme as a simple algorithm

Source (Shoup, Remark 4.2.1). The scheme of Theorem 4.3 can easily be turned into a simple
algorithm on input `a ≥ b ≥ 0`: initialize `r ← a`, `r' ← b`, `s ← 1`, `s' ← 0`, `t ← 0`,
`t' ← 1` and, while `r' ≠ 0`, set `q ← ⌊r / r'⌋`, `r'' ← r mod r'` and
`(r, s, t, r', s', t') ← (r', s', t', r'', s - s' * q, t - t' * q)`; finally output
`d ← r`, `s`, `t`.

The observable algorithm is the existing owner `EuclidSequence.ExtendedEuclidTrace`, whose
canonical instance `ExtendedEuclidTrace.canonical` is built from the computable register recursion
`stepRegister`. Its output triple is read off by the projections `output`, `outS`, and `outT`.
The two correctness claims of the source (`d = gcd(a, b)` and `a * s + b * t = d`) are stated
below as atomic labeled companions on the canonical trace, and the generic companions
`output_eq_natGcd`, `bezout` are recorded in the labeled check block.

Statements only: every theorem-like proof body is `:= sorry`.
-/

@[expose] public section

namespace EuclidSequence

/-- Remark 4.2.1 (1): the extended Euclidean algorithm on `a ≥ b ≥ 0` outputs
`d ← r` equal to `gcd(a, b)`. The concrete algorithm object is
`ExtendedEuclidTrace.canonical a b hab hz`, whose registers `r`, `r'`, coefficient columns
`s`, `t`, quotient column `q`, remainder column `r''`, and iteration count `stepCount` are the
computable data of the source's loop. -/
theorem extEuclid_gcd_eq (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    (ExtendedEuclidTrace.canonical a b hab hz).output = (Nat.gcd a b : ℤ) :=
  sorry

/-- Remark 4.2.1 (2): the coefficients `s`, `t` output by the extended Euclidean algorithm on
`a ≥ b ≥ 0`, read off as `outS`, `outT` of the canonical trace, satisfy the Bézout identity
`a * s + b * t = d` with `d` the output `d ← r`. -/
theorem extEuclid_bezout (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    (a : ℤ) * (ExtendedEuclidTrace.canonical a b hab hz).outS +
        (b : ℤ) * (ExtendedEuclidTrace.canonical a b hab hz).outT =
      (ExtendedEuclidTrace.canonical a b hab hz).output :=
  sorry

end EuclidSequence

/-! ### Labeled interface of the algorithm owner

Remark 4.2.1: the concrete algorithm object is `ExtendedEuclidTrace.canonical`, and its
source outputs `d ← r`, `s`, `t` are the projections `output`, `outS`, `outT`. The generic
correctness companions `output_eq_natGcd` and `bezout` apply to any `ExtendedEuclidTrace` and
specialize to the two labeled theorems above. -/
#check @EuclidSequence.ExtendedEuclidTrace.canonical

#check @EuclidSequence.ExtendedEuclidTrace.output

#check @EuclidSequence.ExtendedEuclidTrace.outS

#check @EuclidSequence.ExtendedEuclidTrace.outT

#check @EuclidSequence.ExtendedEuclidTrace.output_eq_natGcd

#check @EuclidSequence.ExtendedEuclidTrace.bezout
