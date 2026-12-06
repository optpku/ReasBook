/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Torsion subgroups of abelian groups

For an abelian group `G` and `m : ℤ`, write `G[m]` for the `m`-torsion subgroup
`AddSubgroup.torsionBy G m = {a : G | m • a = 0}`.

If every `m`-torsion subgroup of `G` is either all of `G` or finite, and if some
`m`-torsion subgroup is a proper non-trivial subgroup `⊥ < G[m] < ⊤`, then
`G[m]` is finite for every non-zero `m : ℤ`, and in particular it has non-zero
finite cardinality.
-/

public section

universe u

namespace ReasLib.AddCommGroup

variable {G : Type u} [AddCommGroup G]

/-- The `m`-torsion subgroup of `G` is all of `G` if and only if every element of `G` is
annihilated by `m`. -/
theorem torsionBy_eq_top_iff_forall_smul_eq_zero (m : ℤ) :
    AddSubgroup.torsionBy G m = ⊤ ↔ ∀ a : G, m • a = 0 :=
  sorry

/-- If every `m`-torsion subgroup of `G` is either all of `G` or finite, and if some
`m`-torsion subgroup is a proper non-trivial subgroup, then every non-zero `m`-torsion
subgroup of `G` is finite. -/
theorem torsionBy_finite_of_forall_eq_top_or_finite
    (h₁ : ∀ m : ℤ, AddSubgroup.torsionBy G m = ⊤ ∨ Finite (AddSubgroup.torsionBy G m))
    (h₂ : ∃ m : ℤ, ⊥ < AddSubgroup.torsionBy G m ∧ AddSubgroup.torsionBy G m < ⊤) :
    ∀ m : ℤ, m ≠ 0 → Finite (AddSubgroup.torsionBy G m) :=
  sorry

/-- Under the dichotomy and properness hypotheses on the `m`-torsion subgroups of `G`, every
non-zero `m`-torsion subgroup has non-zero finite cardinality. -/
theorem torsionBy_natCard_ne_zero_of_forall_eq_top_or_finite
    (h₁ : ∀ m : ℤ, AddSubgroup.torsionBy G m = ⊤ ∨ Finite (AddSubgroup.torsionBy G m))
    (h₂ : ∃ m : ℤ, ⊥ < AddSubgroup.torsionBy G m ∧ AddSubgroup.torsionBy G m < ⊤) :
    ∀ m : ℤ, m ≠ 0 → Nat.card (AddSubgroup.torsionBy G m) ≠ 0 :=
  sorry

/-- Positive-index form of the torsion finiteness theorem: under the dichotomy and properness
hypotheses, `G[m]` is finite for every `m : ℤ` with `0 < m`. -/
theorem torsionBy_finite_of_forall_eq_top_or_finite_of_pos
    (h₁ : ∀ m : ℤ, AddSubgroup.torsionBy G m = ⊤ ∨ Finite (AddSubgroup.torsionBy G m))
    (h₂ : ∃ m : ℤ, ⊥ < AddSubgroup.torsionBy G m ∧ AddSubgroup.torsionBy G m < ⊤) :
    ∀ m : ℤ, 0 < m → Finite (AddSubgroup.torsionBy G m) :=
  sorry

end ReasLib.AddCommGroup
