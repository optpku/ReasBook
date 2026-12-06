/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.NatCard
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_4

/-!
# Exercise 6.5.4: powers of an abelian group

Shoup, Exercise 6.41 (§6.5). For an abelian group `G` of order `n` and an integer `m`, the power
subgroup `mG = {m • g | g ∈ G}` equals `G` exactly when `gcd(m, n) = 1`.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.5.4: for a finite abelian group `G` and an integer `m`, the power subgroup
`mG = AddSubgroup.map (zsmulAddGroupHom m : G →+ G) ⊤` is all of `G` if and only if
`gcd(m, Nat.card G) = 1`, stated as `Coprime m.natAbs (Nat.card G)`. -/
theorem map_zsmul_top_eq_top_iff_coprime_natCard (G : Type u) [AddCommGroup G] [Finite G]
    (m : ℤ) :
    AddSubgroup.map (zsmulAddGroupHom m : G →+ G) ⊤ = ⊤ ↔
      (m.natAbs).Coprime (Nat.card G) :=
  sorry

/-- Cardinality view of Exercise 6.5.4: the power subgroup `mG` has the same order as `G` if and
only if `m` is coprime to the order of `G`. -/
theorem card_map_zsmul_top_eq_natCard_iff (G : Type u) [AddCommGroup G] [Finite G] (m : ℤ) :
    Nat.card (AddSubgroup.map (zsmulAddGroupHom m : G →+ G) ⊤) = Nat.card G ↔
      (m.natAbs).Coprime (Nat.card G) :=
  sorry

/-- The exponent divides every killing integer. The group order is a sufficient multiple. -/
theorem kills_of_natCard_dvd (G : Type u) [AddCommGroup G] [Finite G] (m : ℤ)
    (h : (Nat.card G : ℤ) ∣ m) : kills G m :=
  sorry

/-- Membership specification for the power subgroup `mG`, the image of
`zsmulAddGroupHom m : G →+ G`: `x ∈ mG` exactly when `x = m • g` for some `g : G`. -/
theorem mem_map_zsmul_top (G : Type u) [AddCommGroup G] (m : ℤ) (x : G) :
    x ∈ AddSubgroup.map (zsmulAddGroupHom m : G →+ G) ⊤ ↔ ∃ g : G, m • g = x :=
  sorry

end Ch6
