/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# `-1` as a quadratic residue modulo a prime

For an odd prime `p`, the residue `-1` is a square in `ZMod p` if and only if `p ≡ 1 (mod 4)`,
equivalently `p % 4 = 1`. The criterion is recorded together with its two directions and its
explicit square-root form: when `p % 4 = 1` there is a `y : ZMod p` with `y ^ 2 = -1`.

The underlying input is the canonical residue-normalized criterion
`ZMod.exists_sq_eq_neg_one_iff`, which reads `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`; the oddness of
`p` converts `p % 4 ≠ 3` into the residue form `p % 4 = 1` used here.
-/

public section

namespace ZMod

/-- For an odd prime `p`, the residue `-1` is a square in `ZMod p` if and only if `p % 4 = 1`. -/
theorem isSquare_neg_one_iff_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 :=
  by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    rcases hodd with ⟨k, hk⟩
    omega

/-- For an odd prime `p`, if `-1` is a square in `ZMod p` then `p % 4 = 1`. -/
theorem mod_four_eq_one_of_isSquare_neg_one {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (h : IsSquare (-1 : ZMod p)) : p % 4 = 1 :=
  sorry

/-- For a prime `p` with `p % 4 = 1`, the residue `-1` is a square in `ZMod p`. -/
theorem isSquare_neg_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h4 : p % 4 = 1) : IsSquare (-1 : ZMod p) :=
  sorry

/-- For a prime `p` with `p % 4 = 1`, there is an explicit square root of `-1` in `ZMod p`. -/
theorem exists_sq_eq_neg_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h4 : p % 4 = 1) : ∃ y : ZMod p, y ^ 2 = -1 :=
  sorry

/-- For a prime `p` with `p % 4 = 1` and a non-square `γ : ZMod p`, the element
`γ ^ ((p - 1) / 4)` squares to `-1`. -/
theorem nonsquare_pow_div_four_sq_eq_neg_one {p : ℕ} [Fact p.Prime] {γ : ZMod p}
    (hp4 : p % 4 = 1) (hγ : ¬ IsSquare γ) : (γ ^ ((p - 1) / 4)) ^ 2 = -1 :=
  by
    have hnz : γ ≠ 0 := by
      intro hz
      apply hγ
      rw [hz]
      exact ⟨0, by simp⟩
    have hpow : ((p - 1) / 4) * 2 = p / 2 := by omega
    rw [← pow_mul, hpow]
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hnz with h | h
    · exact (hγ ((ZMod.euler_criterion p hnz).mpr h)).elim
    · exact h

end ZMod
