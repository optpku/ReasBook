/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import NumberFields_Keune_2023.Ch18.Example_18_161_AbelianClosure
public import NumberFields_Keune_2023.Ch19.Proposition_19_89_GaloisLimit

@[expose] public section

noncomputable section

universe u

namespace Field

variable (K : Type u) [Field K]

noncomputable def maximalAbelianExtension : IntermediateField K (SeparableClosure K) :=
  IntermediateField.fixedField
    (Subgroup.topologicalClosure (commutator Gal(SeparableClosure K/K)))

/-- Companion: elementwise description of `Kᵃᵇ`. An element of `K^sep` lies in `Kᵃᵇ` exactly when
it is fixed by every element of `closure(Gal(K)′)`, the topological closure of the commutator
subgroup of `Gal(K) = Gal(K^sep : K)`. -/
theorem mem_maximalAbelianExtension_iff {x : SeparableClosure K} :
    x ∈ maximalAbelianExtension K ↔
      ∀ σ ∈ (commutator Gal(SeparableClosure K/K)).topologicalClosure, σ x = x := by
  exact ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h _ σ.property⟩

/-- Companion: `Kᵃᵇ` is abelian Galois over `K`. In particular `IsGalois K Kᵃᵇ` is available by
instance search for the items that follow. -/
instance instIsAbelianGalois_maximalAbelianExtension :
    IsAbelianGalois K (maximalAbelianExtension K) := by
  let H : ClosedSubgroup Gal(SeparableClosure K/K) :=
    ⟨(commutator _).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  let e : TopologicalAbelianization Gal(SeparableClosure K/K) ≃* Gal(maximalAbelianExtension K/K) :=
    InfiniteGalois.normalAutEquivQuotient H
  exact { toIsGalois := IsGalois.of_fixedField_normal_subgroup H.1
          is_comm.comm := fun x y => e.symm.injective (by rw [map_mul, map_mul, mul_comm]) }

theorem le_maximalAbelianExtension_iff (E : IntermediateField K (SeparableClosure K)) :
    E ≤ maximalAbelianExtension K ↔ IsAbelianGalois K E := by
  constructor
  · exact fun h => IsAbelianGalois.of_algHom (IntermediateField.inclusion h)
  · intro h
    letI := h
    apply (IntermediateField.le_iff_le _ _).2
    apply Subgroup.topologicalClosure_minimal _ _ (InfiniteGalois.fixingSubgroup_isClosed E)
    rw [← E.restrictNormalHom_ker]
    open scoped IsMulCommutative in
      exact Abelianization.commutator_subset_ker (G := Gal(SeparableClosure K/K))
        (A := Gal(E/K)) (AlgEquiv.restrictNormalHom (F := K) (K₁ := SeparableClosure K) E)

noncomputable def maximalAbelianExtensionGaloisGroupEquivAbelianization :
    Gal(maximalAbelianExtension K/K) ≃* TopologicalAbelianization Gal(SeparableClosure K/K) :=
  (InfiniteGalois.normalAutEquivQuotient
    (⟨Subgroup.topologicalClosure (commutator Gal(SeparableClosure K/K)),
      Subgroup.isClosed_topologicalClosure _⟩ : ClosedSubgroup Gal(SeparableClosure K/K))).symm

abbrev AbelianIntermediateFields (K : Type u) [Field K] : Type u :=
  FiniteGaloisIntermediateField K (maximalAbelianExtension K)

/-- Companion: `Kᵃᵇ` is the union of the finite Galois intermediate fields of `Kᵃᵇ : K` indexed by
`A_K`, so the index type `A_K` describes `Kᵃᵇ` as a directed union. -/
theorem iSup_abelianIntermediateFields_eq_top :
    (⨆ L : AbelianIntermediateFields K, (L : IntermediateField K (maximalAbelianExtension K))) =
      ⊤ := FiniteGaloisIntermediateFields.galoisIntermediateField_iSup_eq_top K _

/-- Companion: `K` itself, i.e. `⊥`, is a finite Galois intermediate field of `Kᵃᵇ : K`, so the
index type `A_K` is nonempty. -/
instance instNonempty_abelianIntermediateFields : Nonempty (AbelianIntermediateFields K) :=
  ⟨{ toIntermediateField := ⊥, finiteDimensional := inferInstance, isGalois := inferInstance }⟩

theorem maximalAbelianExtension_eq_abelianClosure :
    maximalAbelianExtension K = IntermediateField.abelianClosure K (SeparableClosure K) := by
  apply le_antisymm
  · exact le_sSup (s := {E : IntermediateField K (SeparableClosure K) | IsAbelianGalois K E})
      (a := maximalAbelianExtension K) (show IsAbelianGalois K (maximalAbelianExtension K) from inferInstance)
  · exact sSup_le fun E h => (le_maximalAbelianExtension_iff K E).2 h

end Field

end
