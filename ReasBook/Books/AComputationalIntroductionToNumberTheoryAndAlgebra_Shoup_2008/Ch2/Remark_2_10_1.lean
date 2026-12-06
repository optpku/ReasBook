/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Remark 2.10.1: the residue class of `p` mod `4` decides quadratic residuosity of `-1`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 60.



The remark introduces no new theorem beyond the companion Theorem 2.10.1. What the remark itself
asserts is the mod-`4` dichotomy on which its phrasing rests: an odd `p` lies in one of the two
classes `p % 4 = 1` and `p % 4 = 3`. That dichotomy is mathlib's `Nat.odd_mod_four_iff`, recorded
below as a labeled check in the source's `p % 2 = 1` framing.
-/

public section

/- Remark 2.10.1: for an odd `p`, either `p % 4 = 1` or `p % 4 = 3`; this is exactly the canonical
mathlib owner `Nat.odd_mod_four_iff`, stated in the source's `p % 2 = 1` framing. -/
#check (Nat.odd_mod_four_iff : ∀ {n : ℕ}, n % 2 = 1 ↔ n % 4 = 1 ∨ n % 4 = 3)

/- Context: the residuosity criterion that the remark motivates is `ZMod.exists_sq_eq_neg_one_iff`,
which is the subject of the companion Theorem 2.10.1 and is not restated here. -/

#check ZMod.exists_sq_eq_neg_one_iff
#check ZMod.mod_four_ne_three_of_sq_eq_neg_one
