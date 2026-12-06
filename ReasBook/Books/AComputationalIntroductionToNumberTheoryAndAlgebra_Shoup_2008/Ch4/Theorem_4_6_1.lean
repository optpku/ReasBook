/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.RationalReconstruction

/-!
# Theorem 4.6.1 (source Theorem 4.8, §4.6): uniqueness in rational reconstruction

Source passage (Shoup, §4.6, "Rational reconstruction", Theorem 4.8):

> Let `n, b, r*, t* ∈ ℤ` with `r* ≥ 0`, `t* > 0`, and `n > 2 * r* * t*`. Further, suppose that
> `r, t, r', t' ∈ ℤ` satisfy `r ≡ b * t (mod n)`, `|r| ≤ r*`, `0 < |t| ≤ t*` and
> `r' ≡ b * t' (mod n)`, `|r'| ≤ r*`, `0 < |t'| ≤ t*`. Then `r / t = r' / t'`.

This is the base uniqueness statement of rational reconstruction: two separately given congruent
pairs inside the same rectangle `|r| ≤ r*`, `0 < |t| ≤ t*` must define the same fraction. It is
independent of the extended Euclidean algorithm (no table, no threshold index): the proof (source
text) subtracts `t` times (4.8) from `t'` times (4.7) to get `r * t' - r' * t ≡ 0 (mod n)`, and
`|r * t' - r' * t| ≤ 2 * r* * t* < n` forces `r * t' - r' * t = 0`.

The canonical reusable core is the denominator-free, cross-multiplied form `r * t' = r' * t`
(it carries no nonzero side conditions and feeds the rational, EEA-based statements of source
Theorem 4.9 in `Ch4.Theorem_4_6_2`), together with its rational companion recovering the source's
literal printed conclusion. In the Lean rendering `|x|` is written `x.natAbs`, so the source
hypothesis `n > 2 * r* * t*` appears as `2 * rStar * tStar < n.natAbs`. Both declarations are
owned by `RationalReconstruction` in `ReasLib.NumberTheory.RationalReconstruction`; this file keeps
the label and the source hypotheses traceable as check-only entries.
-/

/-
Theorem 4.6.1 (1): the cross-multiplied, denominator-free uniqueness core of the source's
`r / t = r' / t'`, owned by `ReasLib.NumberTheory.RationalReconstruction`. The ascribed type spells
out the complete expected signature: all eight integers `n, b, r, t, r', t', r*, t*` explicit, the
standing hypotheses `0 ≤ r*`, `0 < t*`, the size condition `2 * r* * t* < |n|`, both congruences
`· ≡ b * · [ZMOD n]`, and the rectangle bounds `|·| ≤ r*`, `0 < |·| ≤ t*`.
-/
#check (RationalReconstruction.eq_ratio_of_modEq :
  {n b r t r' t' rStar tStar : ℤ} → 0 ≤ rStar → 0 < tStar →
    2 * rStar * tStar < n.natAbs → r ≡ b * t [ZMOD n] → r.natAbs ≤ rStar.natAbs →
    0 < t.natAbs → t.natAbs ≤ tStar.natAbs → r' ≡ b * t' [ZMOD n] →
    r'.natAbs ≤ rStar.natAbs → 0 < t'.natAbs → t'.natAbs ≤ tStar.natAbs → r * t' = r' * t)

/-
Theorem 4.6.1 (2): the source's literal printed conclusion `r / t = r' / t'`, with the denominators
`t`, `t'` made explicitly nonzero, owned by `ReasLib.NumberTheory.RationalReconstruction`. The
ascribed type is the complete expected signature of the companion: the same binders and hypotheses
as in part (1) plus `t ≠ 0` and `t' ≠ 0`, with conclusion `(r : ℚ) / t = (r' : ℚ) / t'`.
-/
#check (RationalReconstruction.divInt_eq_of_modEq :
  {n b r t r' t' rStar tStar : ℤ} → 0 ≤ rStar → 0 < tStar →
    2 * rStar * tStar < n.natAbs → r ≡ b * t [ZMOD n] → r.natAbs ≤ rStar.natAbs →
    0 < t.natAbs → t.natAbs ≤ tStar.natAbs → r' ≡ b * t' [ZMOD n] →
    r'.natAbs ≤ rStar.natAbs → 0 < t'.natAbs → t'.natAbs ≤ tStar.natAbs → t ≠ 0 → t' ≠ 0 →
    (r : ℚ) / t = (r' : ℚ) / t')
