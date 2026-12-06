/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_8_1

/-!
# Theorem 5.8.3 (Shoup, Theorem 5.23): the smallest prime in an arithmetic progression

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4, Theorem 5.23:
there is a constant `c` such that for all `a, d ∈ ℤ` with `d ≥ 2` and `gcd(a, d) = 1`, the least
prime `p ≡ a (mod d)` is at most `c d^{11/2}`. The label "Theorem 5.8.3" is preserved verbatim from
the item metadata even though the source heading reads "Theorem 5.23".

The bound is owned canonically by the declaration `exists_leastPrimeInAP_le_const_mul` of
`Ch5.Exercise_5_8_1`, stated on the chosen least-prime datum `Nat.leastPrimeInAP d a` characterised
by `Nat.leastPrimeInAP_spec`. This file is a check-only bridge to that owner and introduces no
declaration.
-/

/- Theorem 5.8.3 (Shoup, Theorem 5.23, §5.5.4): there is a constant `c > 0` such that for every
modulus `d ≥ 2` and every residue `a` coprime to `d`, the least prime `p ≡ a (mod d)`, namely
`Nat.leastPrimeInAP d a`, is at most `c d^{11/2}`. -/
#check (exists_leastPrimeInAP_le_const_mul :
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℕ, a.Coprime d →
    (Nat.leastPrimeInAP d a : ℝ) ≤ C * (d : ℝ) ^ (11 / 2 : ℝ))
