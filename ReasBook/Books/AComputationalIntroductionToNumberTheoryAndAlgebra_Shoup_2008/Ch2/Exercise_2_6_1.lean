/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Totient

/-!
# Exercise 2.6.1: the totient–gcd–lcm identity

The source asks to show that

`φ(n * m) = gcd(n, m) · φ(lcm(n, m))`,

where `φ` is Euler's totient and `gcd`/`lcm` are the nonnegative representatives fixed in
§2.6 of the book, matching `Nat.gcd`/`Nat.lcm` and `Nat.totient`.

The reusable arithmetic identity `Nat.totient_mul_lcm` and its companion API are owned by
`ReasLib.NumberTheory.Totient`, so later items can import the identity without pulling in this
file. This file records the canonical translation of the source identity and its
source-reading specializations.
-/

/- Exercise 2.6.1: for natural `m` and `n` not both zero,
`φ(n * m) = gcd(n, m) * φ(lcm(n, m))`, read as
`(m * n).totient = m.gcd n * (m.lcm n).totient`; the side condition `m ≠ 0 ∨ n ≠ 0` records the
source's positivity restriction on `φ`. The coprime special case, the equal-argument special case
`φ(n * n) = n * φ(n)`, and the bridge to `Nat.totient_mul` are `Nat.totient_mul_lcm_gcd_eq_one`,
`Nat.totient_mul_lcm_self` and `Nat.totient_mul_lcm_coprime`. -/
#check (Nat.totient_mul_lcm :
  ∀ (m n : ℕ), m ≠ 0 ∨ n ≠ 0 → (m * n).totient = m.gcd n * (m.lcm n).totient)

#check (Nat.totient_mul_lcm_gcd_eq_one :
  ∀ (m n : ℕ), m ≠ 0 → n ≠ 0 → m.gcd n = 1 →
    (m * n).totient = (m.lcm n).totient)

#check (Nat.totient_mul_lcm_coprime :
  ∀ (m n : ℕ), m.Coprime n → (m * n).totient = m.totient * n.totient)

#check (Nat.totient_mul_lcm_self :
  ∀ (n : ℕ), 0 < n → (n * n).totient = n * n.totient)
