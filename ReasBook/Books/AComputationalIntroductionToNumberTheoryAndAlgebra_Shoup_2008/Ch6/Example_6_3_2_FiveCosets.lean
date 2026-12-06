/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Setoid.Partition
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2

open scoped Pointwise

/-!
# The quotient `Z_6 / 3G` and its three cosets

Shoup, Example 6.30 (labelled Example 6.3.2 here): with `G = ZMod 6` and `H = 3G` the subgroup
`{0, 3}`, the quotient `G / H` consists of the three cosets `{0, 3}`, `{1, 4}`, and `{2, 5}`,
each of which contains two residue classes modulo `6`.

The subgroup `H` is the concrete subgroup `AddSubgroup.zmultiples (3 : ZMod 6)`; the quotient owner
is `Ch6.quotientSixModThree`, and the three coset classes are `Ch6.cosetSixZero`,
`Ch6.cosetSixOne`, and `Ch6.cosetSixTwo`. The companion API records the residue classes gathered
by each coset, that these are the only cosets, their disjointness and union, and the cardinality
`2` of each coset. The final bridge `zmodSix_intCast_eq_iff` records that the elements of `G` are
residue classes modulo `6`, i.e. classes of `6ℤ` in `ℤ`.
-/

public section

namespace Ch6

/-- The subgroup `H = 3G = {[0], [3]}` of `G = ZMod 6`. -/
abbrev threeMulZModSix : AddSubgroup (ZMod 6) := AddSubgroup.zmultiples (3 : ZMod 6)

/-- The quotient `G / H = Z_6 / 3G` of the example. -/
abbrev quotientSixModThree : Type := ZMod 6 ⧸ threeMulZModSix

/-- The class map `[a] ↦ [a]_H` from `Z_6` to the quotient `Z_6 / 3G`. -/
def cosetSix (a : ZMod 6) : quotientSixModThree := QuotientAddGroup.mk a

/-- The coset class `[0]_H = {[0], [3]}`. -/
def cosetSixZero : quotientSixModThree := cosetSix 0

/-- The coset class `[1]_H = [1] + H = {[1], [4]}`. -/
def cosetSixOne : quotientSixModThree := cosetSix 1

/-- The coset class `[2]_H = [2] + H = {[2], [5]}`. -/
def cosetSixTwo : quotientSixModThree := cosetSix 2

/-- The class map `cosetSix` is mathlib's quotient class map `QuotientAddGroup.mk`. -/
theorem cosetSix_eq_mk (a : ZMod 6) : cosetSix a = QuotientAddGroup.mk a :=
  sorry

/-- The coset class `[0]_H` is the class of `[0]`. -/
theorem cosetSixZero_apply : cosetSixZero = QuotientAddGroup.mk (0 : ZMod 6) :=
  sorry

/-- The coset class `[1]_H` is the class of `[1]`. -/
theorem cosetSixOne_apply : cosetSixOne = QuotientAddGroup.mk (1 : ZMod 6) :=
  sorry

/-- The coset class `[2]_H` is the class of `[2]`. -/
theorem cosetSixTwo_apply : cosetSixTwo = QuotientAddGroup.mk (2 : ZMod 6) :=
  sorry

/-- Two residues have the same coset class exactly when their difference lies in `H = 3G`. -/
theorem cosetSix_eq_iff_sub_mem (a b : ZMod 6) :
    cosetSix a = cosetSix b ↔ a - b ∈ threeMulZModSix :=
  sorry

/-- The residues whose coset class is `[0]_H` are exactly `{[0], [3]}`. -/
theorem cosetSixZero_set :
    {x : ZMod 6 | cosetSix x = cosetSixZero} = ({(0 : ZMod 6), 3} : Set (ZMod 6)) :=
  sorry

/-- The coset `[1] + H` is exactly the pair of residue classes `{[1], [4]}`. -/
theorem cosetSixOne_set :
    {x : ZMod 6 | cosetSix x = cosetSixOne} = ({(1 : ZMod 6), 4} : Set (ZMod 6)) :=
  sorry

/-- The coset `[2] + H` is exactly the pair of residue classes `{[2], [5]}`. -/
theorem cosetSixTwo_set :
    {x : ZMod 6 | cosetSix x = cosetSixTwo} = ({(2 : ZMod 6), 5} : Set (ZMod 6)) :=
  sorry

/-- The three named coset classes are distinct: `[0]_H ≠ [1]_H`. -/
theorem cosetSixZero_ne_cosetSixOne : cosetSixZero ≠ cosetSixOne :=
  sorry

/-- The three named coset classes are distinct: `[0]_H ≠ [2]_H`. -/
theorem cosetSixZero_ne_cosetSixTwo : cosetSixZero ≠ cosetSixTwo :=
  sorry

/-- The three named coset classes are distinct: `[1]_H ≠ [2]_H`. -/
theorem cosetSixOne_ne_cosetSixTwo : cosetSixOne ≠ cosetSixTwo :=
  sorry

/-- The cosets `{[0], [3]}`, `{[1], [4]}`, and `{[2], [5]}` are the only cosets of `H` in `G`. -/
theorem eq_cosetSix_zero_or_one_or_two (q : quotientSixModThree) :
    q = cosetSixZero ∨ q = cosetSixOne ∨ q = cosetSixTwo :=
  sorry

/-- The coset `[0]_H = {[0], [3]}` contains two elements. -/
theorem card_cosetSixZero : Nat.card {x : ZMod 6 | cosetSix x = cosetSixZero} = 2 :=
  sorry

/-- The coset `[1] + H = {[1], [4]}` contains two elements. -/
theorem card_cosetSixOne : Nat.card {x : ZMod 6 | cosetSix x = cosetSixOne} = 2 :=
  sorry

/-- The coset `[2] + H = {[2], [5]}` contains two elements. -/
theorem card_cosetSixTwo : Nat.card {x : ZMod 6 | cosetSix x = cosetSixTwo} = 2 :=
  sorry

/-- A residue class `[k] ∈ Z_6`, for `k ∈ ℤ`, is a residue class modulo `6`: `[k] = [n]` exactly
when `6` divides `k - n`. -/
theorem zmodSix_intCast_eq_iff_dvd_sub (k n : ℤ) :
    (k : ZMod 6) = (n : ZMod 6) ↔ (6 : ℤ) ∣ k - n :=
  sorry

/-- The elements of `Z_6` are the cosets of `6ℤ` in `ℤ`: the cast `k ↦ [k]` from `ℤ` to `ZMod 6`
is exactly the class map `ℕ`-side normalization of `ℤ ⧸ 6ℤ`. -/
theorem quotientZMultiplesSix_eq_intCast (k : ℤ) :
    (Int.quotientZMultiplesNatEquivZMod 6) (QuotientAddGroup.mk k) = (k : ZMod 6) :=
  sorry

/-- The subgroup `3G` is the source's set of residue classes `{[0], [3]}`. -/
theorem threeMulZModSix_coe :
    (threeMulZModSix : Set (ZMod 6)) = {(0 : ZMod 6), 3} :=
  sorry

/-- The additive coset `[a] + H` gathers exactly the residues whose coset class is `[a]_H`. -/
theorem cosetSix_eq_addCoset (a : ZMod 6) :
    {x : ZMod 6 | cosetSix x = cosetSix a} =
      a +ᵥ (threeMulZModSix : Set (ZMod 6)) :=
  sorry

/-- The additive coset `[0] + H` is the pair of residue classes `{[0], [3]}`. -/
theorem cosetSixZero_addCoset :
    (0 : ZMod 6) +ᵥ (threeMulZModSix : Set (ZMod 6)) = {(0 : ZMod 6), 3} :=
  sorry

/-- The additive coset `[1] + H` is the pair of residue classes `{[1], [4]}`. -/
theorem cosetSixOne_addCoset :
    (1 : ZMod 6) +ᵥ (threeMulZModSix : Set (ZMod 6)) = {(1 : ZMod 6), 4} :=
  sorry

/-- The additive coset `[2] + H` is the pair of residue classes `{[2], [5]}`. -/
theorem cosetSixTwo_addCoset :
    (2 : ZMod 6) +ᵥ (threeMulZModSix : Set (ZMod 6)) = {(2 : ZMod 6), 5} :=
  sorry

/-- The three source cosets `{[0], [3]}`, `{[1], [4]}`, `{[2], [5]}` are pairwise disjoint. -/
theorem cosetSix_disjoint :
    Pairwise (Function.onFun Disjoint fun a : ZMod 6 ↦
      ({x : ZMod 6 | cosetSix x = cosetSix a} : Set (ZMod 6))) :=
  sorry

/-- The three source cosets `{[0], [3]}`, `{[1], [4]}`, `{[2], [5]}` cover `Z_6`. -/
theorem cosetSix_union :
    ({(0 : ZMod 6), 3} : Set (ZMod 6)) ∪ {(1 : ZMod 6), 4} ∪ {(2 : ZMod 6), 5} =
      Set.univ :=
  sorry

/-- The cosets of `H` in `G` form a partition of the set `Z_6` of residue classes. -/
theorem cosetSix_partition :
    Setoid.IsPartition ({S : Set (ZMod 6) | ∃ a : ZMod 6, S = {x | cosetSix x = cosetSix a}}) :=
  sorry

end Ch6

end
