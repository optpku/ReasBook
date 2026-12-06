/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Residue criteria for small primes (Shoup, §12.1 "The Legendre symbol")

The residue criterion for `5` modulo an odd prime `p`. Because `5 ≡ 1 (mod 4)`, quadratic
reciprocity gives `(5 | p) = (p | 5)`, and the squares modulo `5` other than `0` are `1` and `4`;
equivalently `p ≡ ±1 (mod 5)`.

The Legendre-symbol statement `legendreSym.five_eq_one_iff_mod_five` is this module's main owner;
the square-residue reading is the companion `legendreSym.isSquare_five_iff_mod_five`.
-/

public section

namespace legendreSym

/-- Example 12.1.3: for an odd prime `p`, `5` is a quadratic residue modulo `p`, i.e.
`legendreSym p (5 : ℤ) = 1`, if and only if `p ≡ ±1 (mod 5)`, written as `p % 5 = 1` or
`p % 5 = 4`. The proof uses `5 ≡ 1 (mod 4)` and quadratic reciprocity `(5 | p) = (p | 5)`. -/
theorem five_eq_one_iff_mod_five {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (5 : ℤ) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4 :=
  sorry

/-- Square-level form of the criterion for `5`: since `5 ≠ 0` modulo an odd prime `p`, the residue
`5 : ZMod p` is a square if and only if `p % 5 = 1` or `p % 5 = 4`. -/
theorem isSquare_five_iff_mod_five {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h5 : (5 : ZMod p) ≠ 0) :
    IsSquare (5 : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 4 :=
  sorry

end legendreSym

end
