/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Remark 2.9.5: the square sign rules in `Z_p^*`

Source (Shoup, §2.9): for an odd prime `p`, products of square and non-square classes in
`Z_p^* = (ZMod p)ˣ` follow

- `square × square = square`,
- `square × non-square = non-square`,
- `non-square × non-square = square`.

The formal owner of "is a square" is mathlib's `IsSquare` on the multiplicative group
`(ZMod p)ˣ`; the bundled set of squares is `Subgroup.square (ZMod p)ˣ`, whose carrier is
definitionally `{s | IsSquare s}` (`Subgroup.coe_square`, `Subgroup.mem_square`).

The squares form a subgroup of index two, so the other coset consists
of all non-squares. Multiplication of cosets gives the three rules.

The elements `0` are deliberately absent: the source works in `Z_p^*`, not in `Z_p`.
Statements only; every proof body is `:= sorry`.
-/

public section

namespace ZMod.Units

/-- A square unit exists in `Z_p^*` for an odd prime `p`; the witness is `1`. -/
theorem exists_isSquare_unit (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    ∃ u : (ZMod p)ˣ, IsSquare u :=
  sorry

/-- For an odd prime `p`, a non-square unit exists in `Z_p^*` by the index-two square subgroup. -/
theorem exists_not_isSquare_unit (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    ∃ u : (ZMod p)ˣ, ¬ IsSquare u :=
  sorry

/-- For a prime `p ≡ 3 (mod 4)`, the unit `-1` of `Z_p^*` is not a square. -/
theorem not_isSquare_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ¬ IsSquare (-1 : (ZMod p)ˣ) :=
  sorry

/-- Remark 2.9.5 (1): the product of two squares in `Z_p^*` is a square, i.e.
`square × square = square`. -/
theorem oddPrime_square_mul_square (p : ℕ) [Fact p.Prime] {a b : (ZMod p)ˣ}
    (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a * b) :=
  sorry

/-- Remark 2.9.5 (2): the product of a square and a non-square in `Z_p^*` is a non-square, i.e.
`square × non-square = non-square`. -/
theorem oddPrime_square_mul_nonsquare (p : ℕ) [Fact p.Prime] (hpodd : Odd p) {a b : (ZMod p)ˣ}
    (ha : IsSquare a) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) :=
  sorry

/-- Remark 2.9.5 (3): the product of two non-squares in `Z_p^*` is a square, i.e.
`non-square × non-square = square`. -/
theorem oddPrime_nonsquare_mul_nonsquare (p : ℕ) [Fact p.Prime] (hpodd : Odd p) {a b : (ZMod p)ˣ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) :=
  sorry

end ZMod.Units
