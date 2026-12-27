/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.FreeAbelianGroup

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

def normElement {G : Type u} [Group G] [Fintype G] (U : Subgroup G) : MonoidAlgebra ℤ G :=
  ∑ σ : U, MonoidAlgebra.single (σ : G) 1

open Classical in
/-- Unfolding of the norm element: `N_U` is the sum of the group-ring basis elements `σ` over the
elements `σ ∈ U`. -/
theorem normElement_def {G : Type u} [Group G] [Fintype G] (U : Subgroup G) :
    normElement U = ∑ σ : U, MonoidAlgebra.single (σ : G) 1 := rfl

open Classical in
/-- The coefficients of the norm element `N_U`: the coefficient of `g` is `1` when `g ∈ U` and `0`
otherwise, i.e. `N_U = ∑_{σ ∈ U} σ` in the group ring `ℤ[G]`. -/
theorem normElement_coeff {G : Type u} [Group G] [Fintype G] (U : Subgroup G) (g : G) :
    (normElement U).coeff g = if g ∈ U then 1 else 0 := by
  classical
  simp only [normElement, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply]
  by_cases hg : g ∈ U
  · rw [if_pos hg, Finset.sum_eq_single (⟨g, hg⟩ : U)]
    · simp
    · intro a _ h
      have ha : (a : G) ≠ g := fun e ↦ h (Subtype.ext e)
      simp [ha]
    · simp
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro a _
    have ha : (a : G) ≠ g := fun e ↦ hg (e ▸ a.property)
    simp [ha]

open Classical in

def normMap (G : Type u) [Group G] [Fintype G] :
    FreeAbelianGroup (Subgroup G) →+ MonoidAlgebra ℤ G :=
  FreeAbelianGroup.lift fun U ↦ normElement U

open Classical in
/-- The value of `π_G` on the basis element `U ∈ Σ(G)` of `ℤΣ(G)`: `π_G(U) = N_U`. -/
theorem normMap_of {G : Type u} [Group G] [Fintype G] (U : Subgroup G) :
    normMap G (FreeAbelianGroup.of U) = normElement U :=
  FreeAbelianGroup.lift_apply_of _ _

def normRelation (G : Type u) [Group G] [Fintype G] :
    AddSubgroup (FreeAbelianGroup (Subgroup G)) :=
  (normMap G).ker

/-- Unfolding of the norm-relation group `NR(G)` as the kernel of the norm map `π_G`. -/
theorem normRelation_def (G : Type u) [Group G] [Fintype G] :
    normRelation G = (normMap G).ker := rfl

/-- Membership in `NR(G)`: an element of `ℤΣ(G)` is a norm relation of `G` exactly when `π_G`
annihilates it. -/
theorem mem_normRelation_iff {G : Type u} [Group G] [Fintype G]
    (x : FreeAbelianGroup (Subgroup G)) :
    x ∈ normRelation G ↔ normMap G x = 0 := Iff.rfl

open Classical in

def IsNormRelation {G : Type u} [Group G] [Fintype G] (n : Subgroup G →₀ ℤ) : Prop :=
  ∑ U ∈ n.support, n U • normElement U = 0

open Classical in
/-- Unfolding of `IsNormRelation`: `∑_U n_U U` is a norm relation of `G` exactly when the
group-ring combination `∑_U n_U • N_U` of the norm elements `N_U` vanishes. -/
theorem isNormRelation_iff {G : Type u} [Group G] [Fintype G] (n : Subgroup G →₀ ℤ) :
    IsNormRelation n ↔ ∑ U ∈ n.support, n U • normElement U = 0 := Iff.rfl

/-- Bridge between the coefficient presentation `∑_U n_U U` and the bundled kernel `NR(G)`:
`IsNormRelation n` holds exactly when the element of `ℤΣ(G)` with coefficients `n` lies in `NR(G)`,
i.e. exactly when `π_G` annihilates it. -/
theorem isNormRelation_iff_mem_normRelation {G : Type u} [Group G] [Fintype G]
    (n : Subgroup G →₀ ℤ) :
    IsNormRelation n ↔ Finsupp.toFreeAbelianGroup n ∈ normRelation G := by
  classical
  have hn : (∑ U ∈ n.support, Finsupp.single U (n U)) = n := Finsupp.sum_single n
  have h : normMap G (Finsupp.toFreeAbelianGroup n) =
      ∑ U ∈ n.support, n U • normElement U := calc
    _ = normMap G (Finsupp.toFreeAbelianGroup (∑ U ∈ n.support, Finsupp.single U (n U))) :=
      congrArg (fun q ↦ normMap G (Finsupp.toFreeAbelianGroup q)) hn.symm
    _ = _ := by
      simp only [map_sum, Finsupp.toFreeAbelianGroup_single, map_zsmul, normMap_of]
  change (∑ U ∈ n.support, n U • normElement U = 0) ↔
    normMap G (Finsupp.toFreeAbelianGroup n) = 0
  rw [h]

end NumberField
