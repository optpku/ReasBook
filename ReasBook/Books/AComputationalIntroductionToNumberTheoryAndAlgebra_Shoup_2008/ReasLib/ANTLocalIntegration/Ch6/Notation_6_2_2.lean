/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Notation 6.2.2: multiplicative power subgroups `G^m` and `G{m}`

Shoup, §6.2. If the abelian group `G` of Theorem 6.2.1 (additively written `mG` and its
`m`-torsion subgroup) is written multiplicatively, the first subgroup is
`G^m := {a^m : a ∈ G}` and the second is `G{m} := {a ∈ G : a^m = 1_G}`, for `m : ℤ`.

The image `{a^m : a ∈ G}` is owned by the range of the canonical power homomorphism
`zpowGroupHom m`, named `powSubgroup m`; the second subgroup is its kernel, named `powKernel m`.
The membership and raw-set readings of both textbook set-builders are recorded as companions.
-/

@[expose] public section

universe u

namespace Ch6

/-- Notation 6.2.2: for an abelian group `G` written multiplicatively, the `m`-th power subgroup
`G^m := {a^m : a ∈ G}`, for an integer exponent `m`. It is the image of the canonical `m`-th power
map `a ↦ a^m`, which mathlib provides as the monoid homomorphism `zpowGroupHom m`. -/
def powSubgroup {G : Type u} [CommGroup G] (m : ℤ) : Subgroup G :=
  (zpowGroupHom m).range

/-- Membership criterion for `powSubgroup m`: `x ∈ G^m` exactly when `x = a^m` for some `a ∈ G`,
the source's set-builder reading `{a^m : a ∈ G}`. -/
theorem powSubgroup_mem {G : Type u} [CommGroup G] (m : ℤ) (x : G) :
    x ∈ powSubgroup m ↔ ∃ a : G, a ^ m = x :=
  sorry

/-- Raw set reading of `powSubgroup m`: the underlying set of `G^m` is the range of the map
`a ↦ a^m`, i.e. the source's set `{a^m : a ∈ G}`. -/
theorem powSubgroup_coe {G : Type u} [CommGroup G] (m : ℤ) :
    ((powSubgroup m : Subgroup G) : Set G) = Set.range (fun a : G ↦ a ^ m) :=
  sorry

/-- The `m`-torsion subgroup `G{m} := {a ∈ G : a^m = 1_G}` of an abelian group `G` written
multiplicatively, for an integer exponent `m`; it is the kernel of the canonical `m`-th power map
`zpowGroupHom m`. -/
def powKernel {G : Type u} [CommGroup G] (m : ℤ) : Subgroup G :=
  MonoidHom.ker (zpowGroupHom m)

/-- Membership criterion for `powKernel m`: `x ∈ G{m}` exactly when `x^m = 1_G`, the source's
set-builder reading `{a ∈ G : a^m = 1_G}`. -/
theorem powKernel_mem {G : Type u} [CommGroup G] (m : ℤ) (x : G) :
    x ∈ powKernel m ↔ x ^ m = 1 :=
  sorry

/-- Raw set reading of `powKernel m`: the underlying set of `G{m}` is `{a ∈ G : a^m = 1_G}`. -/
theorem powKernel_coe {G : Type u} [CommGroup G] (m : ℤ) :
    ((powKernel m : Subgroup G) : Set G) = {x : G | x ^ m = 1} :=
  sorry

end Ch6
