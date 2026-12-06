/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Exercise 6.5.6 foundation: the scalar-multiple subgroups `mG`

Shoup uses the notation `mG := {m·a : a ∈ G}` for an abelian group `G` and an integer `m`
(Exercises 6.41 and 6.43; Example 6.25). The reusable owner of that datum is the range of the
additive scalar endomorphism `a ↦ m • a`, which mathlib provides as `zsmulAddGroupHom m : G →+ G`.
This module packages the bundled subgroup `scalarMultipleRange G m` together with the
membership/set-builder bridges that recover the source's literal `{m·a : a ∈ G}`.

The subgroup datum is concrete (`(zsmulAddGroupHom m).range`, no `sorry`), while the two
membership/set companions are stated here as `:= sorry` proof obligations; later items needing
`mG` (for example a future Exercise 6.41, `mG = G ↔ gcd(m, |G|) = 1`) can import this module
directly.
-/

public section

universe u

namespace Ch6

/-- The scalar-multiple subgroup `mG := {m·a : a ∈ G}` of an abelian group `G`, for an integer `m`.
It is the range of the additive scalar endomorphism `zsmulAddGroupHom m : G →+ G`, bundled as an
`AddSubgroup G`. -/
def scalarMultipleRange (G : Type u) [AddCommGroup G] (m : ℤ) : AddSubgroup G :=
  (zsmulAddGroupHom m).range

/-- Membership criterion for `mG := {m·a : a ∈ G}`: an element `x` lies in
`scalarMultipleRange G m` exactly when `x = m • a` for some `a : G`, recovering the source's
set-builder reading. -/
theorem mem_scalarMultipleRange {G : Type u} [AddCommGroup G] (m : ℤ) (x : G) :
    x ∈ scalarMultipleRange G m ↔ ∃ a : G, m • a = x :=
  sorry

/-- Set-builder reading of the source's `mG := {m·a : a ∈ G}`: the underlying set of
`scalarMultipleRange G m` is exactly the range of `a ↦ m • a`. -/
theorem scalarMultipleRange_coe (G : Type u) [AddCommGroup G] (m : ℤ) :
    (scalarMultipleRange G m : Set G) = Set.range (fun a : G ↦ m • a) :=
  sorry

end Ch6

end
