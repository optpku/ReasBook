/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Data.Set.Finite.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_6_SquareCosets

/-!
# Example 6.3.6: the quotient `Z*_15 / (Z*_15)²` and its multiplication table

The unit group
`Z*_15 = Ch6.unitsFifteen = (ZMod 15)ˣ` has order `8`, its square subgroup
`(Z*_15)² = Ch6.squares` has order `2`, and the quotient `Z*_15 ⧸ (Z*_15)²` has order `4`. The
source names the four cosets `α00 = H`, `α01 = [-1]H`, `α10 = [2]H`, `α11 = [-2]H` and displays
them as the two-element sets `{[1], [4]}`, `{[-1], [-4]}`, `{[2], [-7]}`, `{[-2], [7]}`.

The coset naming and the table data live in `Ch6.Example_6_3_6_SquareCosets`; this file states the
source's order claims, the four coset equalities and set displays, the exhaustion of the quotient,
and the table law. The "renaming" of `Z₂ × Z₂` is Remark 6.3.2.
-/

public section

namespace Ch6

open scoped Pointwise

/-- Example 6.3.6 (1): the multiplicative group `Z*_15 = (ZMod 15)ˣ` has order `8`. The proof is
owned by `Ch6.card_units` of Example 6.2.7. -/
theorem card_unitsFifteen : Nat.card unitsFifteen = 8 :=
  Ch6.card_units

/-- Example 6.3.6 (2): the square subgroup `(Z*_15)²` of `Z*_15` has order `2`. -/
theorem card_squaresFifteen : Nat.card squares = 2 :=
  sorry

/-- Example 6.3.6 (3): the quotient group `Z*_15 ⧸ (Z*_15)²` has order `4`. The proof is owned by
`Ch6.card_unitsFifteenQuotient_squares` of Remark 6.3.2. -/
theorem card_quotientFifteenSquares : Nat.card (unitsFifteen ⧸ squares) = 4 :=
  Ch6.card_unitsFifteenQuotient_squares

/-- Example 6.3.6 (4): `α00 = (Z*_15)²`, i.e. the coset `[(-1)^0 2^0]H = [1]H` of the identity
`[1]` is the square subgroup itself. -/
theorem alpha00_eq_mk : alphasFifteen (0, 0) = QuotientGroup.mk' squares u1 :=
  sorry

/-- Example 6.3.6 (4): `α01 = [-1](Z*_15)²`, the coset of `[(-1)^0 2^1] = [-1]`. -/
theorem alpha01_eq_mk : alphasFifteen (0, 1) = QuotientGroup.mk' squares (-1 : unitsFifteen) :=
  sorry

/-- Example 6.3.6 (4): `α10 = [2](Z*_15)²`, the coset of `[(-1)^1 2^0] = [2]`. -/
theorem alpha10_eq_mk : alphasFifteen (1, 0) = QuotientGroup.mk' squares w2 :=
  sorry

/-- Example 6.3.6 (4): `α11 = [-2](Z*_15)²`, the coset of `[(-1)^1 2^1] = [-2]`. -/
theorem alpha11_eq_mk : alphasFifteen (1, 1) = QuotientGroup.mk' squares wm2 :=
  sorry

/-- Example 6.3.6 (5): the coset `α00 = (Z*_15)²` is `{[1], [4]}`. -/
theorem alpha00_set :
    {x : unitsFifteen | QuotientGroup.mk' squares x = alphasFifteen (0, 0)} = {u1, u4} :=
  sorry

/-- Example 6.3.6 (5): the coset `α01 = [-1](Z*_15)²` is `{[-1], [-4]}`. -/
theorem alpha01_set :
    {x : unitsFifteen | QuotientGroup.mk' squares x = alphasFifteen (0, 1)} =
      {(-1 : unitsFifteen), residueFifteen (-4) (by decide)} :=
  sorry

/-- Example 6.3.6 (5): the coset `α10 = [2](Z*_15)²` is `{[2], [-7]}`. -/
theorem alpha10_set :
    {x : unitsFifteen | QuotientGroup.mk' squares x = alphasFifteen (1, 0)} =
      {u2, residueFifteen (-7) (by decide)} :=
  sorry

/-- Example 6.3.6 (5): the coset `α11 = [-2](Z*_15)²` is `{[-2], [7]}`. -/
theorem alpha11_set :
    {x : unitsFifteen | QuotientGroup.mk' squares x = alphasFifteen (1, 1)} =
      {wm2, u7} :=
  sorry

/-- Example 6.3.6 (6): the four named cosets `α00, α01, α10, α11` exhaust the quotient
`Z*_15 ⧸ (Z*_15)²`, the source's "indeed, the cosets are ...". -/
theorem cosetsFifteen_exhaust (q : unitsFifteen ⧸ squares) :
    ∃ p : Fin 2 × Fin 2, alphasFifteen p = q :=
  sorry

/-- Example 6.3.6 (6): the four named cosets `α00, α01, α10, α11` are pairwise distinct, so they
are exactly the four elements of the quotient; equivalently the naming `Fin 2 × Fin 2 → G ⧸ H` is
injective. -/
theorem alphasFifteen_injective : Function.Injective alphasFifteen :=
  sorry

/-- Example 6.3.6 (7): the multiplication table of the quotient group `Z*_15 ⧸ (Z*_15)²`: the
product of the cosets named by the indices `p` and `q` is the coset named by the componentwise
table `alphaMulFifteen`, with `α00` as the identity. -/
theorem alphaMulFifteen_spec (p q : Fin 2 × Fin 2) :
    alphasFifteen p * alphasFifteen q =
      alphasFifteen (alphaMulFifteen p.1 q.1, alphaMulFifteen p.2 q.2) :=
  sorry

/-- Example 6.3.6 (7): the index table `alphaMulFifteen` of the quotient is componentwise addition
in `ZMod 2`, which is why the displayed table is the addition table of `Z₂ × Z₂`. -/
theorem alphaMulFifteen_eq (i j : Fin 2) : alphaMulFifteen i j = (i + j : ZMod 2) :=
  sorry

end Ch6

end

-- Canonical owners reused by Example 6.3.6: the square subgroup, its quotient and class map.
#check @Subgroup.square
#check @Subgroup.mem_square
#check @QuotientGroup.mk'
#check @Ch6.squares_eq_powSubgroup_two
