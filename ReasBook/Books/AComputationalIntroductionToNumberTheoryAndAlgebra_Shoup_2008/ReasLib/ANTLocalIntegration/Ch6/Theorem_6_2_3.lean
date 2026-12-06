/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Theorem 6.2.3: the subgroups of `ℤ` are the subgroups `mℤ`

Shoup, Theorem 6.9 (labelled Theorem 6.2.3 here), §6.2. Every subgroup `G` of the additive group
`ℤ` is `mℤ` for a unique non-negative integer `m`, and for non-negative integers `m₁`, `m₂` one has
`m₁ℤ ⊆ m₂ℤ` if and only if `m₂ ∣ m₁`.

Translation. The subgroup `mℤ` is mathlib's `AddSubgroup.zmultiples (m : ℤ)`, a bundled
`AddSubgroup ℤ`. Existence of the non-negative multiple uses the canonical cyclic classification
of subgroups of `ℤ`; the uniqueness is stated over `ℕ` (it would fail over `ℤ`, where
`mℤ = (-m)ℤ`). The inclusion is stated symmetrically over `ℤ` as a bridge and in the source's
`ℕ` form. The divisibility direction is `m₂ ∣ m₁`, corresponding to the antitone order reversal
between `(ℕ, ∣)` and the lattice of subgroups.
-/

public section

namespace Ch6

/-- Theorem 6.2.3 (1): every subgroup `G` of `(ℤ, +)` is `mℤ` for a unique non-negative
integer `m`, i.e. `G = AddSubgroup.zmultiples (m : ℤ)`. -/
theorem eq_zmultiples_of_nonneg (G : AddSubgroup ℤ) :
    ∃! m : ℕ, G = AddSubgroup.zmultiples (m : ℤ) :=
  by
    obtain ⟨a, ha⟩ := G.isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic G)
    have he : G = AddSubgroup.zmultiples (a.natAbs : ℤ) := ha.symm.trans (Int.zmultiples_natAbs a).symm
    refine ⟨a.natAbs, he, fun b hb ↦ ?_⟩
    have hEq := hb.symm.trans he
    have h₁ : (a.natAbs : ℤ) ∣ (b : ℤ) :=
      Int.mem_zmultiples_iff.mp (hEq ▸ AddSubgroup.mem_zmultiples (b : ℤ))
    have h₂ : (b : ℤ) ∣ (a.natAbs : ℤ) :=
      Int.mem_zmultiples_iff.mp (hEq.symm ▸ AddSubgroup.mem_zmultiples (a.natAbs : ℤ))
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp h₂) (Int.natCast_dvd_natCast.mp h₁)

/-- Theorem 6.2.3 (2): for integers `m₁`, `m₂`, the inclusion `m₁ℤ ⊆ m₂ℤ` holds if and only if
`m₂ ∣ m₁`. -/
theorem zmultiples_subset_iff (m₁ m₂ : ℤ) :
    AddSubgroup.zmultiples m₁ ≤ AddSubgroup.zmultiples m₂ ↔ m₂ ∣ m₁ :=
  by
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]

/-- Theorem 6.2.3 (3): for non-negative integers `m₁`, `m₂`, one has
`m₁ℤ ⊆ m₂ℤ` if and only if `m₂ ∣ m₁`. -/
theorem zmultiples_subset_iff_nat (m₁ m₂ : ℕ) :
    AddSubgroup.zmultiples (m₁ : ℤ) ≤ AddSubgroup.zmultiples (m₂ : ℤ) ↔ m₂ ∣ m₁ :=
  by
    rw [zmultiples_subset_iff, Int.natCast_dvd_natCast]

end Ch6

end
