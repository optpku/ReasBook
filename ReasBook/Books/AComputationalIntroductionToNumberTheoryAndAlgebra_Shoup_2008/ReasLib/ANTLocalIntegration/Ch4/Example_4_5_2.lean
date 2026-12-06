/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Example 4.5.2 (source §4.5, printed as "Example 4.4"): expressing `p := 1009` as a sum of two
squares via the effective Fermat two-squares algorithm

Source passage (Shoup, §4.5):

> "Example 4.4. One can check that `p := 1009` is prime and `p ≡ 1 (mod 4)`. Let us express `p` as a
> sum of squares using the above algorithm. First, we need to find a square root of `-1` modulo `p`.
> … raise this to the power `(p - 1)/4 = 252`. One can calculate that `17^252 ≡ 469 (mod 1009)`, and
> `469^2 ≡ -1 (mod 1009)`. … Now we run the extended Euclidean algorithm on input `p = 1009` and
> `b = 469` … The first `r_j` that falls below the threshold `r* = ⌊√1009⌋ + 1 = 32` is at `j = 4`,
> and so we set `r := 28` and `t := -15`. One verifies that `r^2 + t^2 = 28^2 + 15^2 = 1009 = p`."

This is a *concrete numerical instantiation*, not a general theorem. The general mathematics is
already canonical in mathlib: the two-squares theorem is `Nat.Prime.sq_add_sq` (in the
`p % 4 ≠ 3` form), and the existence of a square root of `-1` modulo a prime is
`ZMod.exists_sq_eq_neg_one_iff` (`IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`). No new reusable owner is
warranted: the item contributes the source's concrete arithmetic facts plus a bridge to those
canonical theorems. The source's `17^252 ≡ 469` computation is not asserted here — the source's
operative output is `469^2 ≡ -1 (mod 1009)`, which is clause (3) below.

The labeled clauses are stated atomically: (1) `1009` is prime; (2) `1009 ≡ 1 (mod 4)`; (3) `469` is
a square root of `-1` mod `1009` (the source's `β`); (4) the extended-Euclid output satisfies
`r ≡ b · t (mod p)` with `r = 28`, `t = -15`; (5) the concrete sum-of-squares equality
`28^2 + 15^2 = 1009`; (6) the source's existential reading `∃ a b, a^2 + b^2 = 1009`. The file
carries statements only: every proof body is `:= sorry`.
-/

public section

/-- Example 4.5.2 (1): the source's starting check that `p := 1009` is prime. -/
theorem prime_1009 : Nat.Prime 1009 :=
  sorry

/-- Example 4.5.2 (2): the source's starting check that `p := 1009 ≡ 1 (mod 4)`. -/
theorem mod_four_1009 : 1009 % 4 = 1 :=
  sorry

/-- Example 4.5.2 (3): the source's found square root `β` of `-1` modulo `p`: raising the random
base `17` to the power `(p - 1)/4 = 252` gives `469`, and `469^2 ≡ -1 (mod 1009)`, stated as the
`ZMod 1009` equality `(469 : ZMod 1009)^2 = -1`. -/
theorem sqrt_neg_one_1009 : (469 : ZMod 1009) ^ 2 = -1 :=
  sorry

/-- Example 4.5.2 (4): the source's extended-Euclid congruence on input `(p, b) = (1009, 469)`: the
row `r = 28`, `t = -15` satisfies `r ≡ b · t (mod p)`, i.e. `28 ≡ 469 · (-15) [ZMOD 1009]`. -/
theorem eea_congruence_1009 : (28 : ℤ) ≡ (469 : ℤ) * (-15) [ZMOD (1009 : ℤ)] :=
  sorry

/-- Example 4.5.2 (5): the source's verified conclusion `r^2 + t^2 = p`, i.e.
`28^2 + 15^2 = 1009`. -/
theorem sq_add_sq_1009 : 28 ^ 2 + 15 ^ 2 = 1009 :=
  sorry

/-- Example 4.5.2 (6): the source's existential reading — `1009` is a sum of two squares. This is
the concrete `p = 1009` instance of the canonical `Nat.Prime.sq_add_sq`. -/
theorem exists_sq_add_sq_1009 : ∃ a b : ℕ, a ^ 2 + b ^ 2 = 1009 :=
  sorry

-- Canonical anchors for this item: the general two-squares theorem and the square-root-of-`-1`
-- criterion are the reusable owners behind the concrete clauses above; `Int.ModEq` and `Int.gcdA`
-- are the ambient congruence / extended-Euclid owners used by clause (4).
#check @Nat.Prime.sq_add_sq
#check @ZMod.exists_sq_eq_neg_one_iff
#check @Int.ModEq
#check @Int.gcdA

end


@[expose] public section

namespace ANT.Ch4

open ANTLocal

theorem two_squares_trial_1009 : (17 : ZMod 1009) ^ 252 = 469 := by
  sorry

theorem two_squares_euclidean_table_1009 :
    Euclid.trace 1009 469 =
      [⟨1009, 1, 0⟩, ⟨469, 0, 1⟩, ⟨71, 1, -2⟩, ⟨43, -6, 13⟩,
       ⟨28, 7, -15⟩, ⟨15, -13, 28⟩, ⟨13, 20, -43⟩,
       ⟨2, -33, 71⟩, ⟨1, 218, -469⟩, ⟨0, -469, 1009⟩] := by
  sorry

end ANT.Ch4
