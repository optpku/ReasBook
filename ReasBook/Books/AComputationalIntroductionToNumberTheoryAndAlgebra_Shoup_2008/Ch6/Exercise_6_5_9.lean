/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Module.Torsion

/-!
# Exercise 6.5.9: non-zero torsion subgroups of a group with an exceptional torsion subgroup

Source: Shoup, Exercise 6.46, §6.5 Cyclic groups (carried under this item's label
`Exercise 6.5.9`).

Suppose `G` is an abelian group such that

(i) for all `m : ℤ`, the `m`-torsion subgroup `G{m} = {a : m • a = 0_G}` is either equal
to `G` or of finite order; and

(ii) for some `m : ℤ`, `{0_G} ⊊ G{m} ⊊ G`, i.e. `G{m}` is a proper non-trivial subgroup.

Then `G{m}` is finite for every non-zero `m : ℤ`.

Translation. The ambient object `G{m} = {a : G : m·a = 0_G}` is mathlib's canonical additive
`m`-torsion subgroup `AddSubgroup.torsionBy G m`, with membership owner
`AddSubgroup.torsionBy.nsmul_iff`; the branch "`G{m}` equals `G`" is
`AddSubgroup.torsionBy G m = ⊤`, and "`G{m}` is of finite order" is
`Finite (AddSubgroup.torsionBy G m)` (cardinality reading `Nat.card`). The proper
non-trivial condition `{0_G} ⊊ G{m} ⊊ G` is
`⊥ < AddSubgroup.torsionBy G m ∧ AddSubgroup.torsionBy G m < ⊤`.

The reusable statements live in `ReasLib.Algebra.Module.Torsion`; this file records the
source entry as a check of the complete expected type together with its companion API.
-/

public section

universe u

/- Exercise 6.5.9: if an abelian group `G` has every `m`-torsion subgroup
`AddSubgroup.torsionBy G m` either equal to all of `G` or finite, and if some `m`-torsion
subgroup is a proper non-trivial subgroup (`⊥ < torsionBy G m < ⊤`), then
`AddSubgroup.torsionBy G m` is finite for every non-zero `m : ℤ`. -/
#check (ReasLib.AddCommGroup.torsionBy_finite_of_forall_eq_top_or_finite :
    ∀ {G : Type u} [AddCommGroup G],
      (∀ m : ℤ, AddSubgroup.torsionBy G m = ⊤ ∨ Finite (AddSubgroup.torsionBy G m)) →
      (∃ m : ℤ, ⊥ < AddSubgroup.torsionBy G m ∧ AddSubgroup.torsionBy G m < ⊤) →
      ∀ m : ℤ, m ≠ 0 → Finite (AddSubgroup.torsionBy G m))

-- Companion API: the elementwise reading of `G{m} = G`, the cardinality corollary, and the
-- positive-index specialization.
#check (ReasLib.AddCommGroup.torsionBy_eq_top_iff_forall_smul_eq_zero :
    ∀ {G : Type u} [AddCommGroup G] (m : ℤ),
      AddSubgroup.torsionBy G m = ⊤ ↔ ∀ a : G, m • a = 0)
#check (ReasLib.AddCommGroup.torsionBy_natCard_ne_zero_of_forall_eq_top_or_finite :
    ∀ {G : Type u} [AddCommGroup G],
      (∀ m : ℤ, AddSubgroup.torsionBy G m = ⊤ ∨ Finite (AddSubgroup.torsionBy G m)) →
      (∃ m : ℤ, ⊥ < AddSubgroup.torsionBy G m ∧ AddSubgroup.torsionBy G m < ⊤) →
      ∀ m : ℤ, m ≠ 0 → Nat.card (AddSubgroup.torsionBy G m) ≠ 0)
#check (ReasLib.AddCommGroup.torsionBy_finite_of_forall_eq_top_or_finite_of_pos :
    ∀ {G : Type u} [AddCommGroup G],
      (∀ m : ℤ, AddSubgroup.torsionBy G m = ⊤ ∨ Finite (AddSubgroup.torsionBy G m)) →
      (∃ m : ℤ, ⊥ < AddSubgroup.torsionBy G m ∧ AddSubgroup.torsionBy G m < ⊤) →
      ∀ m : ℤ, 0 < m → Finite (AddSubgroup.torsionBy G m))
