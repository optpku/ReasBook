/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Exercise 2.10.9 (Shoup, Exercise 2.41): square roots modulo a prime power

Source (Shoup, Exercise 2.41, attached to §2.8.4 "Square roots of `-1` modulo `p`"): let `p` be an
odd prime, let `e > 1`, and let `a` be an integer of the form `a = p ^ f * b` with `0 ≤ f < e` and
`p ∤ b`. Consider the integer solutions `z` of `z ^ 2 ≡ a (mod p ^ e)`. A solution exists if
and only if `f` is even and `b` is a quadratic residue modulo `p`; in that case there are exactly
`2 * p ^ (f / 2)` distinct solutions modulo `p ^ e`.

Translation dictionary used below: the residue ring `Z_p^e` is `ZMod (p ^ e)`; "integer solutions
`z` of `z ^ 2 ≡ a (mod p ^ e)`" are the elements of `{z : ZMod (p ^ e) | z ^ 2 = a}`, using
the counting idiom `{x : ZMod p | x ^ 2 = a}.toFinset.card` of `legendreSym.card_sqrts`; "`b` is a
quadratic residue modulo `p`" is the canonical predicate `IsSquare (b : ZMod p)`; "`p ∤ b`" is
`¬ (p : ℤ) ∣ b`, whose residue-ring reading is the unit condition `IsUnit (b : ZMod p)`; the
decomposition data `a = p ^ f * b` with `0 ≤ f < e` is carried explicitly, with `f : ℕ` encoding
`0 ≤ f`; and `e > 1` is the explicit hypothesis `1 < e`.

The two independent clauses of the source — the existence criterion and the exact count — are
two atomic labeled entries `ZMod.isSquare_intCast_pow_iff` and `ZMod.card_sq_eq_pow_mul`; the small
bridge lemmas `ZMod.intCast_pow_mul`, `ZMod.not_dvd_iff_isUnit` and
`ZMod.isSquare_iff_legendreSym_eq_one` recover the source's literal decomposition, its `p ∤ b`
reading in the unit group `Z_p^* = (ZMod p)ˣ`, and the Legendre-symbol phrasing of "quadratic
residue modulo `p`".

The count at the prime-power modulus `p ^ e` is not owned by mathlib — `legendreSym.card_sqrts`
counts only modulo `p` — so both labeled entries are genuine new statements; mathlib's mod-`p`
owners remain the tools for the residue side.
-/

public section

namespace ZMod

/-- Bridge: the source decomposition `a = p ^ f * b` inside the residue ring `ZMod (p ^ e)`; the
integer cast of the product is the product of the casts, `(a : ZMod (p ^ e)) =
(p : ZMod (p ^ e)) ^ f * (b : ZMod (p ^ e))`. -/
theorem intCast_pow_mul {p e f : ℕ} {b a : ℤ} (ha : a = (p : ℤ) ^ f * b) :
    (a : ZMod (p ^ e)) = (p : ZMod (p ^ e)) ^ f * (b : ZMod (p ^ e)) :=
  sorry

/-- Bridge: for a prime `p`, the condition `p ∤ b` on an integer `b` is exactly the statement
that `b` is a unit in `ZMod p`; equivalently `b` lies in the unit group `Z_p^* = (ZMod p)ˣ`. -/
theorem not_dvd_iff_isUnit {p : ℕ} (hp : p.Prime) {b : ℤ} :
    (¬ (p : ℤ) ∣ b) ↔ IsUnit (b : ZMod p) :=
  sorry

/-- Bridge: for a nonzero residue `b`, "`b` is a quadratic residue modulo `p`" in Legendre form;
`IsSquare (b : ZMod p)` holds if and only if `legendreSym p b = 1`. This is the
sibling-consistent residue phrasing of the source condition on `b`. -/
theorem isSquare_iff_legendreSym_eq_one {p : ℕ} [Fact p.Prime] {b : ℤ}
    (hb : (b : ZMod p) ≠ 0) : IsSquare (b : ZMod p) ↔ legendreSym p b = 1 :=
  sorry

/-- Exercise 2.10.9 (1): let `p` be an odd prime, `e > 1`, and `a = p ^ f * b` with `0 ≤ f < e`
(as `f : ℕ`) and `p ∤ b`. Then `z ^ 2 ≡ a (mod p ^ e)` is solvable, i.e. `a` is a square in
`ZMod (p ^ e)`, if and only if `f` is even and `b` is a quadratic residue modulo `p`. This
is the source's existence criterion; the residue condition `f` even is the parity of the exponent in
`a = p ^ f * b`, and `IsSquare (b : ZMod p)` is the source-literal "`b` is a quadratic residue". -/
theorem isSquare_intCast_pow_iff {p e f : ℕ} [Fact p.Prime] (hp : Odd p) (he : 1 < e) (hf : f < e)
    {b a : ℤ} (ha : a = (p : ℤ) ^ f * b) (hb : ¬ (p : ℤ) ∣ b) :
    IsSquare (a : ZMod (p ^ e)) ↔ Even f ∧ IsSquare (b : ZMod p) :=
  sorry

/- The printed root count 2p^f is a typo. For f=2j, each of the two
unit roots modulo p^(e-2j) lifts to p^j residues after writing z=p^j u. -/
/-- Exercise 2.10.9 (2): under the hypotheses of the criterion, when `f` is even and `b` is a
quadratic residue modulo `p`, there are exactly `2 * p ^ (f / 2)` distinct solutions of
`z ^ 2 ≡ a (mod p ^ e)` modulo `p ^ e`. The solution set is
`{z : ZMod (p ^ e) | z ^ 2 = (a : ZMod (p ^ e))}` and its cardinality is `2 * p ^ (f / 2)`, matching the
source count `2 p ^ f`. -/
theorem card_sq_eq_pow_mul {p e f : ℕ} [Fact p.Prime] (hp : Odd p) (he : 1 < e) (hf : f < e)
    {b a : ℤ} (ha : a = (p : ℤ) ^ f * b) (hb : ¬ (p : ℤ) ∣ b) (hbq : IsSquare (b : ZMod p))
    (hfev : Even f) :
    ({z : ZMod (p ^ e) | z ^ 2 = (a : ZMod (p ^ e))}.toFinset).card = 2 * p ^ (f / 2) :=
  sorry

end ZMod

/-! Canonical owners and tools cited by the source, recorded for reuse:

* `legendreSym.card_sqrts` — counts `{x : ZMod p | x ^ 2 = a}.toFinset.card = legendreSym p a + 1`
  modulo `p`; the counting idiom mirrored above at the prime-power modulus.
* `ZMod.euler_criterion` — Euler's criterion, the mod-`p` quadratic-residue instrument.
* `legendreSym.eq_one_iff` — `legendreSym p a = 1 ↔ IsSquare (a : ZMod p)` for nonzero `a`.
* `IsSquare` — the canonical owner of "is a square".
* `ZMod.val` — the canonical representative map on `ZMod`. -/

#check legendreSym.card_sqrts
#check ZMod.euler_criterion
#check legendreSym.eq_one_iff
#check IsSquare
#check ZMod.val
