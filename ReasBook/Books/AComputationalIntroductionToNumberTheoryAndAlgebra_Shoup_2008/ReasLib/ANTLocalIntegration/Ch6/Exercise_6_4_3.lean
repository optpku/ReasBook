/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Exercise 6.4.3: images of subgroup sums and scalar multiples under a homomorphism

Shoup, Exercise 6.24 (carried under this item's label `Exercise 6.4.3`): let `ρ : G →+ G'` be a
homomorphism of abelian groups, let `H, K ≤ G` be subgroups, and let `m` be a positive integer.
Then `ρ(H + K) = ρ(H) + ρ(K)` and `ρ(mH) = mρ(H)`, where `H + K := {a + b : a ∈ H, b ∈ K}` and
`mH := {m·a : a ∈ H}`.

Translation. Subgroups are bundled `AddSubgroup` objects and `ρ` is a bundled additive-group
homomorphism. The source's subgroup sum `H + K` is the lattice supremum `H ⊔ K`, whose underlying
set is `{a + b : a ∈ H, b ∈ K}` by `AddSubgroup.mem_sup`; the image `ρ(H)` is `H.map ρ`; and the
scalar multiple `mH` is the image `H.map (zsmulAddGroupHom m)` of the additive scalar endomorphism
`a ↦ m • a`. The two displayed equalities are the atomic declarations `exercise_6_4_3_add` and
`exercise_6_4_3_zsmul`, tagged `Exercise 6.4.3 (1)` and `(2)`.
-/

public section

universe u v

namespace Ch6

/-- Exercise 6.4.3 (1): a group homomorphism `ρ : G →+ G'` of abelian groups preserves the
subgroup sum, i.e. `ρ(H + K) = ρ(H) + ρ(K)`. With `H + K` read as the lattice supremum `H ⊔ K`
and `ρ(-)` as `.map ρ`, this is the equality `(H ⊔ K).map ρ = H.map ρ ⊔ K.map ρ`. -/
theorem exercise_6_4_3_add {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G →+ G') (H K : AddSubgroup G) :
    (H ⊔ K).map ρ = H.map ρ ⊔ K.map ρ :=
  sorry

/-- Exercise 6.4.3 (2): a group homomorphism `ρ : G →+ G'` of abelian groups commutes with scalar
multiples of subgroups, i.e. `ρ(mH) = mρ(H)`. With `mH` read as `H.map (zsmulAddGroupHom m)` and
`ρ(-)` as `.map ρ`, this is `(H.map (zsmulAddGroupHom m)).map ρ =
(H.map ρ).map (zsmulAddGroupHom m)`; it is the naturality of subgroup image under the additive
scalar endomorphism `a ↦ m • a`, for every integer `m`. -/
theorem exercise_6_4_3_zsmul {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G →+ G') (H : AddSubgroup G) (m : ℤ) :
    (H.map (zsmulAddGroupHom m)).map ρ = (H.map ρ).map (zsmulAddGroupHom m) :=
  sorry

/-! ### Companion bridges

The source's raw set-builder readings `H + K = {a + b : a ∈ H, b ∈ K}` and
`mH = {m·a : a ∈ H}`, recovered from the canonical bundled owners above. -/

/-- Membership criterion for the source's subgroup sum `H + K`: an element `x` of `G` lies in
`H ⊔ K` exactly when `x = a + b` for some `a ∈ H` and `b ∈ K`, the source's set-builder reading
`{a + b : a ∈ H, b ∈ K}`. -/
theorem mem_exercise_6_4_3_add {G : Type u} [AddCommGroup G] (H K : AddSubgroup G) (x : G) :
    x ∈ H ⊔ K ↔ ∃ a ∈ H, ∃ b ∈ K, a + b = x :=
  sorry

/-- Membership criterion for the source's scalar multiple `mH`: an element `x` of `G` lies in
`H.map (zsmulAddGroupHom m)` exactly when `x = m • a` for some `a ∈ H`, the source's set-builder
reading `{m·a : a ∈ H}`. -/
theorem mem_exercise_6_4_3_zsmul {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (m : ℤ)
    (x : G) :
    x ∈ H.map (zsmulAddGroupHom m) ↔ ∃ a ∈ H, m • a = x :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.4.3: additive-subgroup image and its lattice
-- behavior, and the additive scalar endomorphism `a ↦ m • a`.
#check @AddSubgroup.map_sup
#check @AddSubgroup.map_map
#check @AddSubgroup.mem_map
#check @AddSubgroup.mem_sup
#check @zsmulAddGroupHom
#check @zsmulAddGroupHom_apply
#check @Ch6.exercise_6_4_3_add
#check @Ch6.exercise_6_4_3_zsmul
