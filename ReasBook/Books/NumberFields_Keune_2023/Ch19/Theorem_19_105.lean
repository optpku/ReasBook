/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Definition_19_104
public import NumberFields_Keune_2023.Ch19.Proposition_19_83
public import Mathlib.FieldTheory.Galois.Profinite

/-! # Theorem 19.80 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberFieldText.Ch19

open CategoryTheory

/-- For a finite Galois stage `L`, the field `L'` fixed by its commutator subgroup. -/
abbrev commutatorFixedField {K : Type u} [Field K]
    (L : FiniteGaloisIntermediateField K (SeparableClosure K)) : IntermediateField K L :=
  IntermediateField.fixedField (commutator Gal(L/K))

/-- At each finite Galois stage, the abelianized Galois group is the Galois group of `L'`. -/
def abelianizedStageGaloisEquiv {K : Type u} [Field K]
    (L : FiniteGaloisIntermediateField K (SeparableClosure K)) :
    Abelianization Gal(L/K) ≃* Gal(commutatorFixedField L/K) :=
  IsGalois.normalAutEquivQuotient (commutator Gal(L/K))

/-- The finite-stage identifications carry the abelianized transition maps to
restriction to the corresponding commutator-fixed fields. -/
theorem abelianizedStageGaloisEquiv_restrict {K : Type u} [Field K]
    {L M : FiniteGaloisIntermediateField K (SeparableClosure K)}
    (h : L ⟶ M) (σ : Gal(M/K)) :
    abelianizedStageGaloisEquiv L
        ((ProfiniteGrp.abIso (finGaloisGroupFunctor K (SeparableClosure K))).map h.op
          (Abelianization.of σ)) =
      AlgEquiv.restrictNormalHom (commutatorFixedField L)
        ((finGaloisGroupFunctor K (SeparableClosure K)).map h.op σ) := by
  rfl

/-- The Galois group of the maximal abelian extension is the inverse limit over its
finite Galois subextensions, with restriction maps. -/
def maximalAbelianGaloisEquivFiniteStageLimit (K : Type u) [Field K] :
    Gal(Field.maximalAbelianExtension K/K) ≃ₜ*
      ProfiniteGrp.limit
        (InfiniteGalois.asProfiniteGaloisGroupFunctor K (Field.maximalAbelianExtension K)) :=
  InfiniteGalois.continuousMulEquivToLimit K (Field.maximalAbelianExtension K)

/-- A topological group isomorphism transports the closed commutator subgroup
and induces an isomorphism of the corresponding topological abelianizations. -/
def topologicalAbelianizationCongr {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H := by
  have hm : (commutator G).map e.toMulEquiv.toMonoidHom = commutator H := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective, commutator_def]
  have hc : (commutator G).topologicalClosure.map e.toMulEquiv.toMonoidHom =
      (commutator H).topologicalClosure := by
    apply SetLike.coe_injective
    change e '' closure (commutator G : Set G) = closure (commutator H : Set H)
    exact (e.toHomeomorph.image_closure _).trans
      (congrArg closure (congrArg (fun S : Subgroup H => (S : Set H)) hm))
  let q := QuotientGroup.congr _ _ e.toMulEquiv hc
  refine { q with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact continuous_quotient_mk'.comp e.continuous
  · apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact continuous_quotient_mk'.comp e.symm.continuous

theorem maximalAbelianGaloisEquivCommutatorFixedStageLimit (K : Type u) [Field K] :
    Nonempty (Gal(Field.maximalAbelianExtension K/K) ≃ₜ*
      ProfiniteGrp.limit
        (ProfiniteGrp.abIso (finGaloisGroupFunctor K (SeparableClosure K)) ⋙
          forget₂ FiniteGrp ProfiniteGrp)) := by
  let E := SeparableClosure K
  let G := Gal(E/K)
  let H : ClosedSubgroup G := ⟨(commutator G).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  let e : TopologicalAbelianization G ≃* Gal(Field.maximalAbelianExtension K/K) :=
    InfiniteGalois.normalAutEquivQuotient H
  have hc : Continuous e := by
    apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact InfiniteGalois.restrictNormalHom_continuous (Field.maximalAbelianExtension K)
  let et : TopologicalAbelianization G ≃ₜ* Gal(Field.maximalAbelianExtension K/K) :=
    { Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc with map_mul' := e.map_mul }
  let a := InfiniteGalois.continuousMulEquivToLimit K E
  have hπ : ProfiniteGrp.SurjectiveProjections (InfiniteGalois.asProfiniteGaloisGroupFunctor K E) := by
    intro j σ
    obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective E σ
    exact ⟨a τ, hτ⟩
  exact ⟨(et.symm.trans (topologicalAbelianizationCongr a)).trans
    (ProfiniteGrp.abelianizationLimitIso _ hπ)⟩

end NumberFieldText.Ch19
