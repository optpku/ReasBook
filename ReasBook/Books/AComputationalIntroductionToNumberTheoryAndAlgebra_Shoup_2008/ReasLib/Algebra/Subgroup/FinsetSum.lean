/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Basic

/-!
# Finite sums of additive subgroups

The finite sum `finsetSum H s` of the additive subgroups `H i`, `i ∈ s`, is the additive closure
of the union `⋃ i ∈ s, H i`. It is characterized by the summand-inclusion, containment and
membership criteria, and over a finite index type it agrees with the lattice supremum `⨆ i, H i`.
-/

public section

universe u v

namespace AddSubgroup

variable {ι : Type v} {G : Type u} [AddGroup G]

/-- The finite sum `finsetSum H s` of the additive subgroups `H i`, `i ∈ s`, defined as the
additive closure of the union `⋃ i ∈ s, H i`. -/
def finsetSum (H : ι → AddSubgroup G) (s : Finset ι) : AddSubgroup G :=
  AddSubgroup.closure (⋃ i ∈ s, H i)

/-- An element `x` belongs to the finite sum `finsetSum H s` exactly when it belongs to the
additive closure of the union `⋃ i ∈ s, H i`. -/
theorem mem_finsetSum {H : ι → AddSubgroup G} {s : Finset ι} {x : G} :
    x ∈ finsetSum H s ↔ x ∈ AddSubgroup.closure (⋃ i ∈ s, H i) :=
  sorry

/-- Every summand `H i` with `i ∈ s` is contained in the finite sum `finsetSum H s`. -/
theorem mem_finsetSum_of_mem {H : ι → AddSubgroup G} {s : Finset ι} {i : ι} {x : G}
    (hi : i ∈ s) (hx : x ∈ H i) :
    x ∈ finsetSum H s :=
  sorry

/-- A subgroup `K` contains the finite sum `finsetSum H s` exactly when it contains every
summand `H i` with `i ∈ s`. -/
theorem finsetSum_le_iff {H : ι → AddSubgroup G} {s : Finset ι} {K : AddSubgroup G} :
    finsetSum H s ≤ K ↔ ∀ i ∈ s, H i ≤ K :=
  sorry

/-- The finite sum of a family of additive subgroups over a finite index type agrees with the
lattice supremum: `finsetSum H Finset.univ = ⨆ i, H i`. -/
theorem finsetSum_eq_iSup [Fintype ι] (H : ι → AddSubgroup G) :
    finsetSum H Finset.univ = ⨆ i, H i :=
  sorry

end AddSubgroup

end
