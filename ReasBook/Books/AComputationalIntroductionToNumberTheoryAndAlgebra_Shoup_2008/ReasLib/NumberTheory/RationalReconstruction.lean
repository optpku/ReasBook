/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Order.Lemmas
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat

/-!
# Uniqueness in rational reconstruction

Fix a modulus `n`, a multiplier `b`, and a rectangle `|r| ≤ r*`, `0 < |t| ≤ t*`. The reconstruction
problem asks for an integer pair `(r, t)` with `r ≡ b * t (mod n)` inside that rectangle. This
module records the basic uniqueness fact: when `n` is larger than twice the area of the rectangle,
two such pairs `(r, t)` and `(r', t')` define the same fraction, `r / t = r' / t'`.

The reusable core is the denominator-free cross-multiplied form `r * t' = r' * t`, which requires no
nonzero side conditions on `t` and `t'`; the literal fractional form `(r : ℚ) / t = (r' : ℚ) / t'`
is its companion and carries the explicit nonzero denominators needed by field division.
-/

@[expose] public section

namespace RationalReconstruction

/-- Uniqueness of the reconstructed fraction, in denominator-free form: if two integer pairs
`(r, t)` and `(r', t')` both satisfy the congruence `x ≡ b * y (mod n)` inside the rectangle
`|r| ≤ r*`, `0 < |t| ≤ t*` and `|r'| ≤ r*`, `0 < |t'| ≤ t*`, and if the modulus satisfies
`2 * r* * t* < |n|`, then `r * t' = r' * t`. The size condition is stated with `n.natAbs`, the
Lean rendering of `|n|`, so that it is the source inequality `n > 2 * r* * t*` for every integer
modulus. Congruences are written with the mathlib notation `· ≡ · [ZMOD ·]` and absolute values as
`x.natAbs`. -/
theorem eq_ratio_of_modEq {n b r t r' t' rStar tStar : ℤ}
    (hrStar : 0 ≤ rStar) (htStar : 0 < tStar) (hbig : 2 * rStar * tStar < n.natAbs)
    (hr : r ≡ b * t [ZMOD n]) (hrb : r.natAbs ≤ rStar.natAbs) (ht_pos : 0 < t.natAbs)
    (htb : t.natAbs ≤ tStar.natAbs) (hr' : r' ≡ b * t' [ZMOD n])
    (hr'b : r'.natAbs ≤ rStar.natAbs) (ht'_pos : 0 < t'.natAbs)
    (ht'b : t'.natAbs ≤ tStar.natAbs) :
    r * t' = r' * t :=
  by
    have hc : r * t' ≡ r' * t [ZMOD n] := by
      have h₁ := hr.mul_right t'
      have h₂ := hr'.mul_right t
      exact h₁.trans (by simpa only [mul_assoc, mul_comm t t'] using h₂.symm)
    have hdiv := Int.modEq_iff_dvd.mp hc
    have hbigN : 2 * rStar.natAbs * tStar.natAbs < n.natAbs := by
      apply Int.ofNat_lt.mp
      simpa only [Int.natCast_mul, Int.natAbs_of_nonneg hrStar, Int.natAbs_of_nonneg htStar.le, Nat.cast_ofNat] using hbig
    have hbound : (r' * t - r * t').natAbs < n.natAbs := by
      apply lt_of_le_of_lt _ hbigN
      calc
        _ ≤ (r' * t).natAbs + (r * t').natAbs := Int.natAbs_sub_le _ _
        _ ≤ rStar.natAbs * tStar.natAbs + rStar.natAbs * tStar.natAbs := by
          simpa only [Int.natAbs_mul] using Nat.add_le_add (Nat.mul_le_mul hr'b htb) (Nat.mul_le_mul hrb ht'b)
        _ = _ := by rw [mul_assoc, two_mul]
    by_cases hn : r * t' = r' * t
    · exact hn
    · exact ((not_le_of_gt hbound) (Int.natAbs_le_of_dvd_ne_zero hdiv (sub_ne_zero.mpr (Ne.symm hn)))).elim

/-- The fractional form of rational reconstruction uniqueness: under the hypotheses of
`eq_ratio_of_modEq`, together with the nonzero denominators `t ≠ 0` and `t' ≠ 0` required by field
division, the two pairs determine the same rational number, `(r : ℚ) / t = (r' : ℚ) / t'`. -/
theorem divInt_eq_of_modEq {n b r t r' t' rStar tStar : ℤ}
    (hrStar : 0 ≤ rStar) (htStar : 0 < tStar) (hbig : 2 * rStar * tStar < n.natAbs)
    (hr : r ≡ b * t [ZMOD n]) (hrb : r.natAbs ≤ rStar.natAbs) (ht_pos : 0 < t.natAbs)
    (htb : t.natAbs ≤ tStar.natAbs) (hr' : r' ≡ b * t' [ZMOD n])
    (hr'b : r'.natAbs ≤ rStar.natAbs) (ht'_pos : 0 < t'.natAbs)
    (ht'b : t'.natAbs ≤ tStar.natAbs) (ht : t ≠ 0) (ht' : t' ≠ 0) :
    (r : ℚ) / t = (r' : ℚ) / t' :=
  by
    have eq := eq_ratio_of_modEq hrStar htStar hbig hr hrb ht_pos htb hr' hr'b ht'_pos ht'b
    have hq : (t : ℚ) ≠ 0 := by exact_mod_cast ht
    have hq' : (t' : ℚ) ≠ 0 := by exact_mod_cast ht'
    apply (div_eq_div_iff (G₀ := ℚ) hq hq').2
    exact_mod_cast eq

end RationalReconstruction

end
