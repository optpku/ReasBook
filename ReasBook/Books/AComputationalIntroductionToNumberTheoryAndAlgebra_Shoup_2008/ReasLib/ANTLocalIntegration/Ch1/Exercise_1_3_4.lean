/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_4

/-!
# Exercise 1.3.4: regrouping the finite gcd and lcm

The source (Section 1.3, "Some consequences of unique factorization") asks, for integers
`a₁, …, a_k` with `k > 1`, to show that the normalized `k`-ary greatest common divisor and least
common multiple are unchanged by left- and right-associated binary regrouping:
`gcd(a₁, …, a_k) = gcd(a₁, gcd(a₂, …, a_k)) = gcd(gcd(a₁, …, a_{k−1}), a_k)` and the analogous
identity for `lcm`.

The family is rendered as `a : Fin (k + 1) → ℤ`, so the source condition `k > 1` is carried by the
index shape and every displayed subfamily is nonempty. The `k`-ary and binary operations are
mathlib's normalized `Finset.gcd` and `Finset.lcm` on the canonical `NormalizedGCDMonoid ℤ`
instance, together with the `Int.gcd`/`Int.lcm` bridges valued in `ℕ`. Each of the four
regrouping identities is stated atomically below.
-/

public section

namespace Int

/-- The tail of a nonempty family `a : Fin (k + 1) → ℤ`, i.e. the source entries `a₂, …, a_k`. -/
def gcdLcmTail {k : ℕ} (a : Fin (k + 1) → ℤ) (i : Fin k) : ℤ := a i.succ

/-- The first part of a nonempty family `a : Fin (k + 1) → ℤ`, i.e. the source entries
`a₁, …, a_{k−1}`. -/
def gcdLcmInit {k : ℕ} (a : Fin (k + 1) → ℤ) (i : Fin k) : ℤ := a i.castSucc

/-- The last entry of a nonempty family `a : Fin (k + 1) → ℤ`, i.e. the source entry `a_k`, as a
one-entry family. -/
def gcdLcmLast {k : ℕ} (a : Fin (k + 1) → ℤ) (_ : Fin 1) : ℤ := a (Fin.last k)

/-- Exercise 1.3.4 (1): left regrouping of the greatest common divisor. For integers
`a₁, …, a_k` with `k > 1`, `gcd(a₁, …, a_k) = gcd(a₁, gcd(a₂, …, a_k))`, where the inner gcd is
the normalized `Finset.gcd` of the tail and the outer gcd is the binary `Int.gcd`, valued in `ℕ`. -/
theorem gcd_eq_gcd_gcd_tail {k : ℕ} (a : Fin (k + 1) → ℤ) :
    (Int.gcd (a 0) ((Finset.univ : Finset (Fin k)).gcd (gcdLcmTail a)) : ℤ) =
      (Finset.univ : Finset (Fin (k + 1))).gcd a := sorry

/-- Exercise 1.3.4 (2): right regrouping of the greatest common divisor. For integers
`a₁, …, a_k` with `k > 1`, `gcd(a₁, …, a_k) = gcd(gcd(a₁, …, a_{k−1}), a_k)`, where the inner gcd
is the normalized `Finset.gcd` of the initial segment and the outer gcd is the binary `Int.gcd`,
valued in `ℕ`. -/
theorem gcd_eq_gcd_init_gcd {k : ℕ} (a : Fin (k + 1) → ℤ) :
    (Int.gcd ((Finset.univ : Finset (Fin k)).gcd (gcdLcmInit a))
      (gcdLcmLast a ⟨0, Nat.zero_lt_one⟩) : ℤ) =
      (Finset.univ : Finset (Fin (k + 1))).gcd a := sorry

/-- Exercise 1.3.4 (3): left regrouping of the least common multiple. For integers
`a₁, …, a_k` with `k > 1`, `lcm(a₁, …, a_k) = lcm(a₁, lcm(a₂, …, a_k))`, where the inner lcm is
the normalized `Finset.lcm` of the tail and the outer lcm is the binary `Int.lcm`, valued in `ℕ`. -/
theorem lcm_eq_lcm_lcm_tail {k : ℕ} (a : Fin (k + 1) → ℤ) :
    (Int.lcm (a 0) ((Finset.univ : Finset (Fin k)).lcm (gcdLcmTail a)) : ℤ) =
      (Finset.univ : Finset (Fin (k + 1))).lcm a := sorry

/-- Exercise 1.3.4 (4): right regrouping of the least common multiple. For integers
`a₁, …, a_k` with `k > 1`, `lcm(a₁, …, a_k) = lcm(lcm(a₁, …, a_{k−1}), a_k)`, where the inner lcm
is the normalized `Finset.lcm` of the initial segment and the outer lcm is the binary `Int.lcm`,
valued in `ℕ`. -/
theorem lcm_eq_lcm_init_lcm {k : ℕ} (a : Fin (k + 1) → ℤ) :
    (Int.lcm ((Finset.univ : Finset (Fin k)).lcm (gcdLcmInit a))
      (gcdLcmLast a ⟨0, Nat.zero_lt_one⟩) : ℤ) =
      (Finset.univ : Finset (Fin (k + 1))).lcm a := sorry

end Int

end
