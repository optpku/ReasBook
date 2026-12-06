/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Example 6.2.10: `H + H` versus `2H`

Shoup, Example 6.2.10, §6.2. For a subgroup `H` of an abelian group `G`, the sum `H + H` need not
agree with the doubled subgroup `2H`. The source's witness is `ℤ`: `ℤ + ℤ = ℤ`, while
`2ℤ ≠ ℤ`.

Inside an abelian group, `H + H` is the least subgroup containing the pointwise sums
`x + y` with `x, y ∈ H`, which is the interior sum `H ⊔ H` of the subgroup lattice, and `2H` is
the image of `H` under the additive endomorphism `x ↦ 2 • x`. The latter owner is
`Ch6.doubleSubgroup` below; `Ch6.doubleSubgroup_int` identifies `2ℤ` with
`AddSubgroup.zmultiples 2`.
-/

@[expose] public section

universe u

namespace Ch6

variable {A : Type u}

/-- The doubled subgroup `2H` of `H`, defined as the image of `H` under the additive
endomorphism `x ↦ 2 • x`. Concretely, `x ∈ 2H` exactly when `x = 2 • y` for some `y ∈ H`. -/
def doubleSubgroup [AddCommGroup A] (H : AddSubgroup A) : AddSubgroup A :=
  H.map (nsmulAddMonoidHom 2)

/-- Characterization of `Ch6.doubleSubgroup`: `x ∈ 2H` exactly when `x = 2 • y` for some `y ∈ H`. -/
theorem mem_doubleSubgroup [AddCommGroup A] (H : AddSubgroup A) (x : A) :
    x ∈ doubleSubgroup H ↔ ∃ y ∈ H, 2 • y = x :=
  sorry

/-- The source's `2ℤ` is `Ch6.doubleSubgroup ⊤` for the ambient group `ℤ`. -/
theorem doubleSubgroup_int :
    doubleSubgroup (⊤ : AddSubgroup ℤ) = AddSubgroup.zmultiples 2 :=
  sorry

/-- In a nontrivial torsion-free abelian group, doubling a proper subgroup `H` yields a proper
subgroup `2H`, since `2H ⊆ H`. -/
theorem doubleSubgroup_ne_top [AddCommGroup A] [IsAddTorsionFree A] [Nontrivial A]
    (H : AddSubgroup A) (hH : H ≠ ⊤) : doubleSubgroup H ≠ ⊤ :=
  sorry

/-- The integer witness `2ℤ ≠ ℤ`. -/
theorem doubleSubgroup_ne_top_int : doubleSubgroup (⊤ : AddSubgroup ℤ) ≠ ⊤ :=
  sorry

/-- The interior sum of the whole subgroup with itself is again the whole subgroup,
the formal counterpart of `ℤ + ℤ = ℤ`. -/
theorem top_sup_top [AddCommGroup A] : (⊤ : AddSubgroup A) ⊔ ⊤ = ⊤ :=
  sorry

/-- Example 6.2.10 (1): In `ℤ`, the doubled subgroup `2ℤ` is not the whole group `ℤ`, that is,
`2ℤ ≠ ℤ`. -/
theorem example_6_2_10_double :
    doubleSubgroup (⊤ : AddSubgroup ℤ) ≠ (⊤ : AddSubgroup ℤ) :=
  doubleSubgroup_ne_top_int

/-- Example 6.2.10 (2): In `ℤ`, `ℤ + ℤ = ℤ`, where `ℤ + ℤ` is the interior sum of the subgroup
lattice. -/
theorem example_6_2_10_sum :
    (⊤ : AddSubgroup ℤ) ⊔ (⊤ : AddSubgroup ℤ) = (⊤ : AddSubgroup ℤ) :=
  top_sup_top

end Ch6
