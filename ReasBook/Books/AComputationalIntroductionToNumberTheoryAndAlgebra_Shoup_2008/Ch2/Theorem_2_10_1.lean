/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.QuadraticResidue.NegOne
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Theorem 2.10.1: `-1` is a quadratic residue mod `p` iff `p ≡ 1 (mod 4)`

Source (Shoup, Theorem 2.31, §2.8.4 "Square roots of `-1` modulo `p`"): let `p` be an odd prime.
Then `-1` is a quadratic residue modulo `p` if and only if `p ≡ 1 (mod 4)`. The source proof is the
Euler-criterion computation `(-1) ^ ((p - 1) / 2) ≡ 1 (mod p)`, which holds exactly when the
exponent `(p - 1) / 2` is even, i.e. when `p ≡ 1 (mod 4)`.

Translation dictionary used below: the residue ring `Z_p` is `ZMod p`; the unit group `Z_p^*` is
`(ZMod p)ˣ`; "`-1` is a quadratic residue modulo `p`" is the canonical mathlib predicate
`IsSquare (-1 : ZMod p)` (matching the sibling items `Remark_2_10_2.lean` and `Remark_2_10_4.lean`);
and the congruence `p ≡ 1 (mod 4)` is the explicit residue condition `p % 4 = 1`. Primality is
carried as the canonical instance `[Fact p.Prime]`, which supplies `Field (ZMod p)`.

The canonical mathlib owner of this mathematics is `ZMod.exists_sq_eq_neg_one_iff`, stated in the
normalized residue form `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`. The reusable source-faithful owner of
the source's `p % 4 = 1` phrasing for an odd prime is the promoted module
`ReasLib/NumberTheory/QuadraticResidue/NegOne.lean`, which re-derives the residue conversion under
the explicit oddness hypothesis. The labeled entry below is a thin check-only bridge to that owner.
-/

public section

variable {p : ℕ} [Fact p.Prime] (hodd : Odd p)

/-
Theorem 2.10.1: let `p` be an odd prime. Then `-1` is a quadratic residue modulo `p` if and only if
`p ≡ 1 (mod 4)`.
-/
#check (ZMod.isSquare_neg_one_iff_mod_four_eq_one hodd : IsSquare (-1 : ZMod p) ↔ p % 4 = 1)

/-! Canonical owners and tools cited by the source, recorded for reuse:

* `ZMod.exists_sq_eq_neg_one_iff` — `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`, the canonical owner.
* `ZMod.mod_four_ne_three_of_sq_eq_neg_one` — the witness-to-residue direction
  `y ^ 2 = -1 → p % 4 ≠ 3`.
* `ZMod.euler_criterion` — Euler's criterion, the instrument named by the source proof. -/

#check ZMod.exists_sq_eq_neg_one_iff
#check ZMod.mod_four_ne_three_of_sq_eq_neg_one
#check ZMod.euler_criterion
