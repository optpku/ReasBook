/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.QuadraticResidue.NegOne

/-!
# Quadratic residuosity of `-1` and the residue class of `p` modulo `4`

For an odd prime `p`, the element `-1` is a quadratic residue modulo `p` exactly when
`p % 4 = 1`. The same criterion is recorded for its Legendre-symbol reading
`legendreSym p (-1) = 1`, and in the source-literal congruence form `(p : ℤ) ≡ 1 [ZMOD 4]`.
-/

public section

namespace legendreSym

/-- Remark 12.1.1 (1): for an odd prime `p`, `-1` is a quadratic residue modulo `p`,
`IsSquare (-1 : ZMod p)`, if and only if `p % 4 = 1`. -/
theorem neg_one_isSquare_iff_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 :=
  sorry

/-- Remark 12.1.1 (2): for an odd prime `p`, the Legendre-symbol value
`legendreSym p (-1)` is `1` if and only if `p % 4 = 1`. -/
theorem neg_one_eq_one_iff_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    legendreSym p (-1) = 1 ↔ p % 4 = 1 :=
  sorry

/-- Remark 12.1.1 (3): for an odd prime `p`, the quadratic residuosity of `-1` modulo `p`
is determined by the residue class of `p` modulo `4`; explicitly, `-1` is a quadratic
residue if and only if `p ≡ 1 (mod 4)`, stated as `(p : ℤ) ≡ 1 [ZMOD 4]`. -/
theorem neg_one_residuosity_determined_by_mod_four {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    IsSquare (-1 : ZMod p) ↔ (p : ℤ) ≡ 1 [ZMOD 4] :=
  sorry

end legendreSym

end

/-!
Reused canonical owners: `ZMod.isSquare_neg_one_iff_mod_four_eq_one` and
`ZMod.exists_sq_eq_neg_one_iff` (through the ReasLib module), together with
`legendreSym.eq_one_iff`, `legendreSym.at_neg_one`, `ZMod.χ₄_nat_one_mod_four`,
`ZMod.χ₄_nat_three_mod_four`, and `Nat.odd_mod_four_iff`.
-/
