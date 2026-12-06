/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_8_Power

/-!
# The quotient `Z*_5 / (Z*_5)^2` and its cosets

Shoup, Example 6.34 (labelled Example 6.3.7 here). With `G = Z*_5 = (ZMod 5)ˣ` the group of units
modulo `5` and `H = G^2 = (Z*_5)^2` the subgroup of squares (owned by `Ch6.powSubgroupFive`), this
module fixes the reusable concrete quotient owner `Ch6.quotientFiveMul := G ⧸ H`, the two coset
classes `Ch6.cosetZero = [1]H` and `Ch6.cosetOne = [2]H`, and their companion API: the unit residues
gathered by each coset, the source's `α₀ = {[±1]}` and `α₁ = {[±2]}`, the order of the quotient, the
multiplication table, and the monoid equivalence with `Additive (ZMod 2)` that renders the source's
identification of the quotient with `Z₂`. The labelled source entry `Example 6.3.7` is stated on top
of this module in `Ch6.Example_6_3_7`.
-/

public section

namespace Ch6

/-- The quotient group `Z*_5 / (Z*_5)^2 = G ⧸ H` of the source, with `G = (ZMod 5)ˣ` the units
modulo `5` and `H = powSubgroupFive 2` the subgroup of squares. -/
abbrev quotientFiveMul : Type := (ZMod 5)ˣ ⧸ powSubgroupFive 2

/-- The coset class `α₀ = [1]H = H` of the source, the class of the identity `[1] ∈ Z*_5`. -/
def cosetZero : quotientFiveMul := QuotientGroup.mk one5

/-- The coset class `α₁ = [2]H` of the source, the class of `[2] ∈ Z*_5`. -/
def cosetOne : quotientFiveMul := QuotientGroup.mk two5

/-- The subgroup of squares is the source's set of unit residues `{[±1]}`. -/
theorem powSubgroupFive_two_coe :
    (powSubgroupFive 2 : Set (ZMod 5)ˣ) = {one5, negOne5} :=
  sorry

/-- The subgroup `(Z*_5)^2` has order `2`. -/
theorem card_powSubgroupFive_two : Nat.card (powSubgroupFive 2) = 2 :=
  sorry

/-- The quotient group `Z*_5 / (Z*_5)^2` has order `2`. -/
theorem card_quotientFiveMul : Nat.card quotientFiveMul = 2 :=
  sorry

/-- The coset `α₀ = [1]H` gathers the unit residues `{[±1]}` of the source. -/
theorem cosetZero_set :
    {x : (ZMod 5)ˣ | QuotientGroup.mk x = cosetZero} = {one5, negOne5} :=
  sorry

/-- The coset `α₁ = [2]H` gathers the unit residues `{[±2]}`, i.e. `{[2], [-2]}`. -/
theorem cosetOne_set :
    {x : (ZMod 5)ˣ | QuotientGroup.mk x = cosetOne} = {two5, -two5} :=
  sorry

/-- A unit `x` has coset class `α₀` exactly when `x ∈ {[±1]}`. -/
theorem mk_eq_cosetZero_iff (x : (ZMod 5)ˣ) :
    QuotientGroup.mk x = cosetZero ↔ x = one5 ∨ x = negOne5 :=
  sorry

/-- A unit `x` has coset class `α₁` exactly when `x ∈ {[±2]}`. -/
theorem mk_eq_cosetOne_iff (x : (ZMod 5)ˣ) :
    QuotientGroup.mk x = cosetOne ↔ x = two5 ∨ x = -two5 :=
  sorry

/-- The two named cosets `α₀` and `α₁` are distinct. -/
theorem cosetZero_ne_cosetOne : cosetZero ≠ cosetOne :=
  sorry

/-- Any element of the quotient group is one of the two named cosets `α₀` or `α₁`. -/
theorem eq_cosetZero_or_cosetOne (q : quotientFiveMul) : q = cosetZero ∨ q = cosetOne :=
  sorry

/-- Table entry `α₀ · α₀ = α₀`. -/
theorem cosetZero_mul_cosetZero : cosetZero * cosetZero = cosetZero :=
  sorry

/-- Table entry `α₀ · α₁ = α₁`. -/
theorem cosetZero_mul_cosetOne : cosetZero * cosetOne = cosetOne :=
  sorry

/-- Table entry `α₁ · α₀ = α₁`. -/
theorem cosetOne_mul_cosetZero : cosetOne * cosetZero = cosetOne :=
  sorry

/-- Table entry `α₁ · α₁ = α₀`. -/
theorem cosetOne_mul_cosetOne : cosetOne * cosetOne = cosetZero :=
  sorry

/-- The residue homomorphism `Z*_5 →* ZMod 2` sending `[1]` to `1` and `[2]`, `[3]`, `[4]` to
`0`: a unit of `ZMod 5` is recorded by an integer representative fully reduced modulo `5`, which is
then read again modulo `2`. -/
noncomputable def unitResidueHom : (ZMod 5)ˣ →* ZMod 2 where
  toFun x := (((x : ZMod 5).val : ℤ) : ZMod 2)
  map_one' := sorry
  map_mul' := sorry

/-- The residue homomorphism kills the squares: `(Z*_5)^2 ⊆ ker unitResidueHom`, every square of
a unit of `ZMod 5` being `[1]` or `[4]`, both `1` modulo `2`. -/
theorem powSubgroupFive_two_le_ker_unitResidueHom :
    powSubgroupFive 2 ≤ unitResidueHom.ker :=
  sorry

/-- The additive group `ZMod 2` and its multiplicative presentation `Multiplicative (ZMod 2)` have
the same product: the identity map carries `a + b` to `ofAdd a · ofAdd b`. -/
theorem zmodTwo_eq_mul_add (a b : ZMod 2) :
    (id (a + b) : Multiplicative (ZMod 2)) =
      Multiplicative.ofAdd a * Multiplicative.ofAdd b :=
  sorry

/-- Structure-preserving identification `ZMod 2 ≃* Multiplicative (ZMod 2)` recording the additive
group `ZMod 2` multiplicatively, matching `g₂ = Multiplicative.ofAdd 1`: the identity map with
multiplication read through `zmodTwo_eq_mul_add`. -/
noncomputable def zmodTwoMulEquiv : ZMod 2 ≃* Multiplicative (ZMod 2) where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul' := fun _ _ => sorry

/-- The sign map `Z*_5 →* Multiplicative (ZMod 2)` descended to the quotient
`Z*_5 / (Z*_5)^2`, sending `α₀` to `1` and `α₁` to `g₂`. -/
noncomputable def quotientSign : quotientFiveMul →* Multiplicative (ZMod 2) :=
  zmodTwoMulEquiv.toMonoidHom.comp
    (QuotientGroup.lift (powSubgroupFive 2) unitResidueHom
      powSubgroupFive_two_le_ker_unitResidueHom)

/-- The nonidentity element `g₂ := Multiplicative.ofAdd 1` of `Z₂`, written multiplicatively; the
source's generator of the two-element group to which `α₁` is sent. -/
def g₂ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

/-- The two elements `1` and `g₂` of the two-element group are distinct. -/
theorem one_ne_g₂ : (1 : Multiplicative (ZMod 2)) ≠ g₂ :=
  sorry

/-- The sign homomorphism of the example is bijective, its domain and codomain being the two cosets
`α₀`, `α₁` and the two elements `0`, `1` of `ZMod 2`. -/
theorem quotientSign_bijective : Function.Bijective quotientSign :=
  sorry

/-- The multiplicative equivalence `Z*_5 / (Z*_5)^2 ≃* Multiplicative (ZMod 2)`, the source's
identification of the quotient with the two-element group `Z₂`, built from the bijective sign
homomorphism `quotientSign`. -/
noncomputable def equivAddZModTwo : quotientFiveMul ≃* Multiplicative (ZMod 2) :=
  MulEquiv.ofBijective quotientSign quotientSign_bijective

/-- The equivalence `equivAddZModTwo` sends `α₀` to the identity `1` of the two-element group. -/
theorem equivAddZModTwo_apply_cosetZero : equivAddZModTwo cosetZero = 1 :=
  sorry

/-- The equivalence `equivAddZModTwo` sends `α₁` to the nonidentity element `g₂` of the two-element
group, so that `α₀` and `α₁` remain distinct under the identification with `Z₂`. -/
theorem equivAddZModTwo_apply_cosetOne : equivAddZModTwo cosetOne = g₂ :=
  sorry

end Ch6

end
