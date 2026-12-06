/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exercise 6.6.8: an abelian group with `mG = G` and `|G{m}| = m ^ 2` for all `m > 0`

Shoup, Exercise 6.53, §6.6 "The structure of finite abelian groups" (carried under this item's
label `Exercise 6.6.8`): let `G` be an abelian group with `mG = G` and `|G{m}| = m ^ 2` for every
`m > 0`. Then `G{m} ≅ Z_m × Z_m` for every `m > 0`.

Translation. `G{m} = {a : (m : ℤ) • a = 0}` is the `m`-torsion subgroup
`AddSubgroup.torsionBy G (m : ℤ)`; `mG = {(m : ℤ) • a : a ∈ G}` is the image of the
multiplication-by-`m` endomorphism `DistribSMul.toLinearMap ℤ G (m : ℤ)`, so `mG = G` reads
`(Submodule.map (DistribSMul.toLinearMap ℤ G (m : ℤ)) ⊤).toAddSubgroup = ⊤`;
`Z_m` is the additive cyclic group `ZMod m`, and the product `Z_m × Z_m` is the
function group `ZMod m × ZMod m`, matching the chapter convention of Exercises 6.6.6 and 6.6.7.
The isomorphism is `Nonempty (· ≃+ ·)`.

The order hypothesis `|G{m}| = m ^ 2` is stated as the literal source hypothesis
`Nat.card (AddSubgroup.torsionBy G (m : ℤ)) = m ^ 2`. The companion `exercise_6_6_8_mem_iff`
recovers the source's defining membership of `G{m}`.
-/

public section

universe u

namespace Ch6

/-- The definitional membership bridge for the source's `G{m}`: `x ∈ G{m}` exactly when
`(m : ℤ) • x = 0`. -/
theorem exercise_6_6_8_mem_iff {G : Type u} [AddCommGroup G] (m : ℕ) (x : G) :
    x ∈ AddSubgroup.torsionBy G (m : ℤ) ↔ (m : ℤ) • x = 0 :=
  sorry

/-- Exercise 6.6.8 (Shoup, Exercise 6.53): if `G` is an abelian group with `mG = G` and
`|G{m}| = m ^ 2` for every `m > 0`, then `G{m} ≅ Z_m × Z_m` for every `m > 0`.

Here `mG` is the image
`(Submodule.map (DistribSMul.toLinearMap ℤ G (m : ℤ)) ⊤).toAddSubgroup` of the
multiplication-by-`m` endomorphism and `G{m}` is `AddSubgroup.torsionBy G (m : ℤ)`;
`Z_m × Z_m` is the function group `ZMod m × ZMod m`, and the isomorphism is
`Nonempty (· ≃+ ·)`. -/
theorem exercise_6_6_8 {G : Type u} [AddCommGroup G]
    (hdiv : ∀ m : ℕ, 0 < m →
      (Submodule.map (DistribSMul.toLinearMap ℤ G (m : ℤ)) ⊤).toAddSubgroup = ⊤)
    (hcard : ∀ m : ℕ, 0 < m → Nat.card (AddSubgroup.torsionBy G (m : ℤ)) = m ^ 2) :
    ∀ m : ℕ, 0 < m →
      Nonempty (AddEquiv (AddSubgroup.torsionBy G (m : ℤ))
        (ZMod m × ZMod m)) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.6.8: the additive `m`-torsion subgroup of an
-- abelian group with its membership API, images/ranges of linear maps of `ℤ`-modules, cardinality
-- of `ZMod`, finite-carrier cardinalities, and the shipped entries.
#check @AddSubgroup.torsionBy
#check @Submodule.mem_torsionBy_iff
#check @Submodule.map
#check @LinearMap.range
#check @Nat.card_zmod
#check @Ch6.exercise_6_6_8_mem_iff
#check @Ch6.exercise_6_6_8
