/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_4

/-!
# Proposition 2.9.1: Euler's criterion in the unit group `Z_p^*`

Source (Shoup, §2.8.1 "Quadratic residues modulo `p`"): for every `α ∈ Z_p^*`,
`α ^ ((p - 1) / 2) = ± 1`, and `α ∈ (Z_p^*)^2` exactly when `α ^ ((p - 1) / 2) = 1`.

Translation dictionary used below: the unit group `Z_p^*` is the bundled unit group `(ZMod p)ˣ`;
`p` prime is carried as `[Fact p.Prime]`; the oddness needed for the `± 1` clause is the explicit
hypothesis `hpodd : Odd p`, and the source's `± 1` is the disjunction `· = 1 ∨ · = -1`. The set of
squares
`(Z_p^*)^2` is `ZMod.Units.mthPowers p 2`, whose canonical predicate form is `IsSquare` on units.

Mathlib owns the underlying criterion with the exponent `p / 2`: `ZMod.euler_criterion_units` and
`ZMod.pow_div_two_eq_neg_one_or_one`. The labeled entries below are thin, source-faithful bridges
keeping the source's prime hypothesis, unit-group carrier, and exponent `(p - 1) / 2`; no new
owner is introduced. Oddness is explicit only on the `± 1` clause, where it is needed to identify
the exponents `p / 2` and `(p - 1) / 2`; the square biconditional holds for every prime.
Statements only; every proof body is `:= sorry`.
-/

public section

namespace ZMod.Units

/-- Proposition 2.9.1 (1): for an odd prime `p` and a unit `α ∈ Z_p^* = (ZMod p)ˣ`, the power
`α ^ ((p - 1) / 2)` is `1` or `-1`. -/
theorem pow_half_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (α : (ZMod p)ˣ) : α ^ ((p - 1) / 2) = 1 ∨ α ^ ((p - 1) / 2) = -1 :=
  sorry

/-- Proposition 2.9.1 (2): for a prime `p` and a unit `α ∈ Z_p^*`, `α` is a square in
`Z_p^*` if and only if `α ^ ((p - 1) / 2) = 1`. -/
theorem isSquare_iff_pow_half_eq_one (p : ℕ) [Fact p.Prime]
    (α : (ZMod p)ˣ) : IsSquare α ↔ α ^ ((p - 1) / 2) = 1 :=
  sorry

/-- Bridge recovering the source's set-of-squares phrasing: for a prime `p` and a unit
`α ∈ (ZMod p)ˣ`, `α ∈ (Z_p^*)^2 = ZMod.Units.mthPowers p 2` if and only if
`α ^ ((p - 1) / 2) = 1`. -/
theorem mthPowers_iff_pow_half_eq_one (p : ℕ) [Fact p.Prime]
    (α : (ZMod p)ˣ) : α ∈ mthPowers p 2 ↔ α ^ ((p - 1) / 2) = 1 :=
  sorry

end ZMod.Units

/-! Canonical API used by the statements above. -/

#check ZMod.euler_criterion_units
#check ZMod.pow_div_two_eq_neg_one_or_one
#check ZMod.Units.mem_mthPowers
#check ZMod.Units.eulerCriterion_sq_iff_pow_div_two_eq_one
#check ZMod.Units.eulerCriterion_pow_div_two_eq_one_or_neg_one

end
