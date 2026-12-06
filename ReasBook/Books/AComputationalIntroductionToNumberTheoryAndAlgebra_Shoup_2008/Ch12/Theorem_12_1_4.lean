/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Theorem 12.1.4 (Shoup, §12.1 "The Legendre symbol")

Source: "If `p` and `q` are distinct odd primes, then
`(p | q) * (q | p) = (-1) ^ ((p - 1)/2 * (q - 1)/2)`."

Translation dictionary: following Definition 12.1.1, the integer-valued symbol `(a | p)` is
mathlib's `legendreSym p a : ℤ`, so `(p | q)` is `legendreSym q p` and `(q | p)` is
`legendreSym p q`. "Distinct odd primes" is `[Fact p.Prime]`, `[Fact q.Prime]`, `p ≠ 2`,
`q ≠ 2`, and `p ≠ q`. For odd `p`, `(p - 1)/2` is `p / 2`, so the source exponent
`(p - 1)/2 * (q - 1)/2` is `(p / 2) * (q / 2)`.

This is exactly mathlib's law of quadratic reciprocity, so the main entry is a canonical reuse
check rather than a wrapper declaration.
-/

/- Theorem 12.1.4: for distinct odd primes `p` and `q`, `legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2))`. -/
#check (legendreSym.quadratic_reciprocity :
  ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime], p ≠ 2 → q ≠ 2 → p ≠ q →
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)))
