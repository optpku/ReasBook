/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Category.Preorder

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace FiniteGaloisIntermediateFields

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]

/-- The functor on `Type u` underlying the inductive system of `𝓕(k : K)`: a member `M` of
`𝓕(k : K)` is sent to the field `M`, and an inclusion `M ≤ N` is sent to the inclusion map
`M → N`. -/
noncomputable def galoisLimitSystemObj : FiniteGaloisIntermediateField k K → Type u :=
  fun M ↦ ↥(M : IntermediateField k K)

/-- The transition map of the inductive system of `𝓕(k : K)` attached to an inclusion `M ≤ N`:
the inclusion map `M → N`. -/
noncomputable def galoisLimitTransition (M N : FiniteGaloisIntermediateField k K) (h : M ≤ N) :
    galoisLimitSystemObj k K M → galoisLimitSystemObj k K N :=
  IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff M N).1 h)

/-- The assignment on morphisms of the inductive system: an inclusion `M ≤ N` of members of
`𝓕(k : K)` gives the inclusion map `M → N`. -/
noncomputable def galoisLimitMap {M N : FiniteGaloisIntermediateField k K} (f : M ⟶ N) :
    galoisLimitSystemObj k K M → galoisLimitSystemObj k K N :=
  galoisLimitTransition k K M N ((FiniteGaloisIntermediateField.le_iff M N).1 (leOfHom f))

noncomputable def galoisLimitSystem : FiniteGaloisIntermediateField k K ⥤ Type u where
  obj := galoisLimitSystemObj k K
  map f := TypeCat.ofHom (galoisLimitMap k K f)
  map_id M := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext rfl

noncomputable def galoisLimitColimitCocone : Cocone (galoisLimitSystem k K) :=
  Types.colimitCocone (galoisLimitSystem k K)

/-- The leg of the canonical Type colimit at a member `M` of `𝓕(k : K)`: the inclusion of `M`
into the colimit `galoisLimitColimitCocone k K`. -/
noncomputable def galoisLimitColimitIncl (M : FiniteGaloisIntermediateField k K) :
    galoisLimitSystemObj k K M → (galoisLimitColimitCocone k K).pt :=
  (galoisLimitColimitCocone k K).ι.app M

noncomputable def galoisLimitCoconeK : Cocone (galoisLimitSystem k K) where
  pt := K
  ι :=
    { app M := TypeCat.ofHom (Subtype.val : galoisLimitSystemObj k K M → K)
      naturality f := by
        intro Y f_1
        apply ConcreteCategory.hom_ext
        intro x
        rfl }

/-- The point of `galoisLimitCoconeK k K` is the ambient field `K`. -/
theorem galoisLimitCoconeK_pt : (galoisLimitCoconeK k K).pt = K := rfl

/-- The leg of `galoisLimitCoconeK k K` at a member `M` of `𝓕(k : K)` is the inclusion of the
field `M` into `K`. -/
theorem galoisLimitCoconeK_ι_app (M : FiniteGaloisIntermediateField k K) :
    ⇑((galoisLimitCoconeK k K).ι.app M) =
      (Subtype.val : galoisLimitSystemObj k K M → K) := rfl

noncomputable def galoisLimitCollapse [IsGalois k K] :
    (galoisLimitColimitCocone k K).pt → K :=
  (Types.colimitCoconeIsColimit (galoisLimitSystem k K)).desc (galoisLimitCoconeK k K)

/-- Spec of the collating map: its value on the class of `x` in the canonical Type colimit is the
image of `x` in `K` under the inclusion `M ⊆ K`, i.e. the colimit legs are exactly the inclusions
`M ⊆ K`. -/
theorem galoisLimitCollapse_spec [IsGalois k K]
    (M : FiniteGaloisIntermediateField k K) (x : galoisLimitSystemObj k K M) :
    galoisLimitCollapse k K (galoisLimitColimitIncl k K M x) =
      (Subtype.val x : K) := by
  exact ConcreteCategory.congr_hom
    ((Types.colimitCoconeIsColimit (galoisLimitSystem k K)).fac (galoisLimitCoconeK k K) M) x

theorem exists_mem [IsGalois k K] (x : K) :
    ∃ M : FiniteGaloisIntermediateField k K, x ∈ (M : IntermediateField k K) := by
  exact ⟨FiniteGaloisIntermediateField.adjoin k {x},
    FiniteGaloisIntermediateField.subset_adjoin k {x} (Set.mem_singleton x)⟩

/-- The field `K` is the union of its finite Galois intermediate fields, stated as the supremum
in the complete lattice of intermediate fields of `K : k`. -/
theorem galoisIntermediateField_iSup_eq_top [IsGalois k K] :
    (⨆ M : FiniteGaloisIntermediateField k K, (M : IntermediateField k K)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨M, hx⟩ := exists_mem k K x
  exact (le_iSup (fun L : FiniteGaloisIntermediateField k K => (L : IntermediateField k K)) M) hx

end FiniteGaloisIntermediateFields
