/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_10_9

/-!
# Exercise 12.1.1 (Shoup, §12.1 "The Legendre symbol"): the residue class of `p` mod 60 for
which `(15 | p) = 1`

Source (Shoup, §12.1, Exercise 12.1): "Characterize those odd primes `p` for which `(15 | p) = 1`,
in terms of the residue class of `p` modulo `60`."

Translation dictionary used below: the Legendre symbol `(15 | p)` is mathlib's `legendreSym p 15`;
"`p` is an odd prime" is `[Fact p.Prime]` together with the explicit hypothesis `p ≠ 2`; and "the
residue class of `p` modulo 60" is the disjunction of explicit integer equalities `p % 60 = …`,
mirroring mathlib's residue-class idiom `ZMod.exists_sq_eq_two_iff` (`IsSquare (2 : ZMod p) ↔
p % 8 = 1 ∨ p % 8 = 7`) rather than introducing a `Finset`/subtype in the public surface.

The classification is the mod-60 intersection, under the Chinese remainder theorem, of the mod-12
and mod-20 sub-criteria for the factors `3` and `5` of `15 = 3 * 5`: multiplicativity
`(15 | p) = (3 | p) * (5 | p)` reduces the criterion to `(3 | p) = 1` (`p % 12 ∈ {1, 11}`) and
`(5 | p) = 1` (`p % 20 ∈ {1, 9, 11, 19}`). These factor criteria are the atomic companion entries
`legendreSym.three_eq_one_iff` and `legendreSym.five_eq_one_iff`; the square-residue reading of the
same answer is the bridge `legendreSym.isSquare_fifteen_iff`.
-/

noncomputable section

public section

namespace legendreSym

/-- Exercise 12.1.1: an odd prime `p` satisfies `(15 | p) = 1` if and only if `p` is congruent
modulo `60` to one of `1, 7, 11, 17, 43, 49, 53, 59`. This is the source's "residue class of `p`
modulo 60" answer stated directly on the Legendre symbol `(15 | p) = legendreSym p 15`. -/
theorem fifteen_eq_one_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (15 : ℤ) = 1 ↔
      p % 60 = 1 ∨ p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 17 ∨
        p % 60 = 43 ∨ p % 60 = 49 ∨ p % 60 = 53 ∨ p % 60 = 59 :=
  sorry

/-- Companion to `legendreSym.fifteen_eq_one_iff`: the `(3 | p)` factor criterion. An odd prime `p`
satisfies `(3 | p) = 1` if and only if `p ≡ 1` or `p ≡ 11` modulo `12`. -/
theorem three_eq_one_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (3 : ℤ) = 1 ↔ p % 12 = 1 ∨ p % 12 = 11 :=
  sorry

/-- Companion to `legendreSym.fifteen_eq_one_iff`: the `(5 | p)` factor criterion. An odd prime `p`
satisfies `(5 | p) = 1` if and only if `p ≡ 1`, `9`, `11`, or `19` modulo `20`. -/
theorem five_eq_one_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (5 : ℤ) = 1 ↔
      p % 20 = 1 ∨ p % 20 = 9 ∨ p % 20 = 11 ∨ p % 20 = 19 :=
  sorry

/-- Companion to `legendreSym.fifteen_eq_one_iff`: the quadratic-residue reading. Whenever `15` is
nonzero modulo `p`, the residue `15 : ZMod p` is a square if and only if `p` is congruent modulo
`60` to one of `1, 7, 11, 17, 43, 49, 53, 59`. The hypothesis `(15 : ZMod p) ≠ 0` (equivalently
`p ≠ 3` and `p ≠ 5`) is needed since `0` is a square but `3, 5 ∉ {1, 7, 11, 17, 43, 49, 53, 59}`; it
matches the project-wide bridge `ZMod.isSquare_iff_legendreSym_eq_one`. -/
theorem isSquare_fifteen_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h15 : (15 : ZMod p) ≠ 0) :
    IsSquare (15 : ZMod p) ↔
      p % 60 = 1 ∨ p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 17 ∨
        p % 60 = 43 ∨ p % 60 = 49 ∨ p % 60 = 53 ∨ p % 60 = 59 :=
  sorry

end legendreSym

end

-- Reused canonical owners: the Legendre symbol itself, its value-at-one / multiplicativity /
-- reduction / reciprocity API, and the project's Legendre-to-square bridge.
#check legendreSym
#check legendreSym.eq_one_iff'
#check legendreSym.mul
#check legendreSym.quadratic_reciprocity'
#check ZMod.isSquare_iff_legendreSym_eq_one
