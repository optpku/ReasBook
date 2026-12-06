/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_10_9

/-!
# Exercise 12.1.2 (Shoup, §12.1 "The Legendre symbol"): the criterion `(-2 | p) = 1` via
`p ≡ 1, 3 (mod 8)` and the representation `p = r ^ 2 + 2 * t ^ 2`

Source (Shoup, §12.1, Exercise 12.1.2): "Let `p` be an odd prime. Show that the following are
equivalent: (a) `(-2 | p) = 1`; (b) `p ≡ 1` or `3 (mod 8)`; (c) `p = r ^ 2 + 2 * t ^ 2` for some
`r, t ∈ ℤ`."

Translation dictionary used below: the Legendre symbol `(-2 | p)` is mathlib's
`legendreSym p (-2)`; "`p` is an odd prime" is `[Fact p.Prime]` together with the explicit
hypothesis
`p ≠ 2`; "`p ≡ 1` or `3 (mod 8)`" is the residue-class disjunction
by the quadratic character form `ZMod.χ₈' p = 1`; and "`p = r ^ 2 + 2 * t ^ 2` for some `r, t ∈ ℤ`"
is the plain existential `∃ r t : ℤ, (p : ℤ) = r ^ 2 + 2 * t ^ 2` over the source's integer carrier.

The three clauses of the source give the four atomic entries below: the pairwise criteria
`neg_two_eq_one_iff` ((a) ↔ (b)) and `neg_two_twoSquares` ((a) ↔ (c)), the new mathematical content
`mod_eight_twoSquares` ((b) ↔ (c), the classical `x ^ 2 + 2 * y ^ 2` criterion for
`p mod 8 ∈ {1, 3}`),
the canonical-owner view `neg_two_eq_one_iff_eight` exposing mathlib's `ZMod.χ₈'`, and the master
3-way statement `neg_two_tfae` presenting the source's "the following are equivalent" as the
conjunction of the three pairwise `_iff`s.

The residue side is owned by mathlib — `legendreSym.at_neg_two` (`legendreSym p (-2) = ZMod.χ₈' p`)
and `ZMod.exists_sq_eq_neg_two_iff` (`IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3`) — and by the
project bridge `ZMod.isSquare_iff_legendreSym_eq_one` (Ch2/Exercise 2.10.9), which reads clause (a)
as `IsSquare ((-2 : ZMod p))`. The representation clause `p = r ^ 2 + 2 * t ^ 2` is not owned by
mathlib (unlike the Fermat two-squares theorem `Nat.Prime.sq_add_sq`, which concerns
`x ^ 2 + y ^ 2`),
so `mod_eight_twoSquares` and `neg_two_twoSquares` are genuine new statements.
-/

noncomputable section

public section

namespace legendreSym

/-- Exercise 12.1.2 (1): for an odd prime `p`, the Legendre symbol `(-2 | p) = legendreSym p (-2)`
equals `1` if and only if `p` is congruent to `1` or `3` modulo `8`. This is the source's
equivalence (a) ↔ (b) stated directly on the Legendre symbol. -/
theorem neg_two_eq_one_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-2) = 1 ↔ p % 8 = 1 ∨ p % 8 = 3 :=
  sorry

/-- Exercise 12.1.2 (2): canonical-owner view of clause (a) via the quadratic character `ZMod.χ₈'`.
For an odd prime `p`, `legendreSym p (-2) = 1` if and only if `ZMod.χ₈' p = 1`. This exposes
mathlib's `legendreSym.at_neg_two` (the identity `legendreSym p (-2) = ZMod.χ₈' p`) and the explicit
description `ZMod.χ₈'_nat_eq_if_mod_eight`, so that later work can rewrite between the
Legendre-symbol
surface and the `ZMod` character surface without unfolding definitions. -/
theorem neg_two_eq_one_iff_eight {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-2) = 1 ↔ ZMod.χ₈' p = 1 :=
  sorry

/-- Exercise 12.1.2 (3): for an odd prime `p`, `p ≡ 1` or `3` modulo `8` if and only if `p` is
represented as `p = r ^ 2 + 2 * t ^ 2` with `r, t ∈ ℤ`. This is the source's equivalence
(b) ↔ (c), the classical `x ^ 2 + 2 * y ^ 2` criterion, stated over the integer carrier of the
source as the existential `∃ r t : ℤ, (p : ℤ) = r ^ 2 + 2 * t ^ 2`. -/
theorem mod_eight_twoSquares {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (p % 8 = 1 ∨ p % 8 = 3) ↔ ∃ r t : ℤ, (p : ℤ) = r ^ 2 + 2 * t ^ 2 :=
  sorry

/-- Exercise 12.1.2 (4): for an odd prime `p`, `(-2 | p) = 1` if and only if `p` is represented as
`p = r ^ 2 + 2 * t ^ 2` with `r, t ∈ ℤ`. This is the source's equivalence (a) ↔ (c), joining the
Legendre-symbol criterion to the representation form. -/
theorem neg_two_twoSquares {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-2) = 1 ↔ ∃ r t : ℤ, (p : ℤ) = r ^ 2 + 2 * t ^ 2 :=
  sorry

/-- Exercise 12.1.2 (5): the source's "the following are equivalent" for an odd prime `p`, assembled
from the three pairwise criteria: `(-2 | p) = 1` is equivalent to `p ≡ 1` or `3` modulo `8`, which
is equivalent to `p = r ^ 2 + 2 * t ^ 2` for some `r, t ∈ ℤ`. This is the conjunction of
`neg_two_eq_one_iff`, `mod_eight_twoSquares` and `neg_two_twoSquares` rather than one monolithic
three-way chain. -/
theorem neg_two_tfae {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (legendreSym p (-2) = 1 ↔ p % 8 = 1 ∨ p % 8 = 3) ∧
      ((p % 8 = 1 ∨ p % 8 = 3) ↔ ∃ r t : ℤ, (p : ℤ) = r ^ 2 + 2 * t ^ 2) ∧
        (legendreSym p (-2) = 1 ↔ ∃ r t : ℤ, (p : ℤ) = r ^ 2 + 2 * t ^ 2) :=
  sorry

end legendreSym

end

/-! Reused canonical owners and tools cited by the source, recorded for reuse:

* `legendreSym.at_neg_two` — `legendreSym p (-2) = ZMod.χ₈' p` for odd `p`, the bridge between the
  Legendre-symbol and quadratic-character surfaces.
* `ZMod.exists_sq_eq_neg_two_iff` — `IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3`, the mod-8
  residue threshold underlying clause (b).
* `ZMod.χ₈'_nat_eq_if_mod_eight` — the explicit description of `ZMod.χ₈'` on naturals, turning
  `ZMod.χ₈' p = 1` into the residue condition `p % 8 = 1 ∨ p % 8 = 3`.
* `legendreSym.eq_one_iff` — `legendreSym p a = 1 ↔ IsSquare (a : ZMod p)` for nonzero `a`.
* `ZMod.isSquare_iff_legendreSym_eq_one` — the project bridge (Ch2/Exercise 2.10.9) recovering
  clause (a) as `IsSquare ((-2 : ZMod p))`.
* `Nat.Prime.sq_add_sq` — Fermat's two-squares theorem, the `x ^ 2 + y ^ 2` analogue of
  clause (c). -/

#check legendreSym
#check legendreSym.at_neg_two
#check ZMod.exists_sq_eq_neg_two_iff
#check ZMod.χ₈'_nat_eq_if_mod_eight
#check ZMod.isSquare_iff_legendreSym_eq_one
