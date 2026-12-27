/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Algebra.Exact.Basic
public import NumberFields_Keune_2023.Ch19.Remark_19_41_InductiveLimit

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TopGrp

noncomputable section

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

/-- Well-definedness of the comparison map on colimit classes: representatives related in the
filtered colimit of `F` have images related in the filtered colimit of `F'`. -/
theorem mapCongrOfClass {F F' : ι ⥤ GrpCat.{u}} (α : F ⟶ F') (sx sy : Σ i, F.obj i) :
    ((F ⋙ forget₂ GrpCat MonCat) ⋙ forget MonCat).ColimitTypeRel sx sy →
      limitLeg F' sx.1 ((α.app sx.1).hom sx.2) = limitLeg F' sy.1 ((α.app sy.1).hom sy.2) := by
  rintro ⟨f, h⟩
  apply Quot.sound
  refine ⟨f, ?_⟩
  change α.app sy.1 sy.2 = F'.map f (α.app sx.1 sx.2)
  change sy.2 = F.map f sx.2 at h
  rw [h]
  exact ConcreteCategory.congr_hom (α.naturality f) sx.2

noncomputable def colimitMap {F F' : ι ⥤ GrpCat.{u}} (α : F ⟶ F') :
    (GrpCat.FilteredColimits.G F : Type u) →* (GrpCat.FilteredColimits.G F' : Type u) where
  toFun x := Quot.liftOn x
    (fun sx : Σ i, F.obj i ↦ limitLeg F' sx.1 ((α.app sx.1).hom sx.2))
    (fun sx sy h ↦ mapCongrOfClass (F := F) (F' := F') (α := α) sx sy h)
  map_one' := by
    let i : ι := Classical.choice inferInstance
    rw [GrpCat.FilteredColimits.colimit_one_eq F i, GrpCat.FilteredColimits.colimit_one_eq F' i]
    change limitLeg F' i ((α.app i).hom 1) = limitLeg F' i 1
    rw [map_one]
  map_mul' := by
    intro x y
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y =>
        let j := IsFiltered.max x.1 y.1
        let f : x.1 ⟶ j := IsFiltered.leftToMax _ _
        let g : y.1 ⟶ j := IsFiltered.rightToMax _ _
        change Quot.liftOn (GrpCat.FilteredColimits.G.mk F x * GrpCat.FilteredColimits.G.mk F y) _ _ =
          GrpCat.FilteredColimits.G.mk F' ⟨x.1, α.app x.1 x.2⟩ *
            GrpCat.FilteredColimits.G.mk F' ⟨y.1, α.app y.1 y.2⟩
        rw [GrpCat.FilteredColimits.colimit_mul_mk_eq F x y j f g,
          GrpCat.FilteredColimits.colimit_mul_mk_eq F' _ _ j f g]
        apply congrArg (limitLeg F' j)
        change (α.app j).hom (_ * _) = _ * _
        rw [map_mul]
        exact congrArg₂ _ (ConcreteCategory.congr_hom (α.naturality f) x.2)
          (ConcreteCategory.congr_hom (α.naturality g) y.2)

/-- The normal form of the induced limit map on component elements: `colimitMap α` sends the class
of `x : F.obj i` to the class of `α.app i x`. -/
theorem colimitMap_apply {F F' : ι ⥤ GrpCat.{u}} (α : F ⟶ F') (i : ι) (x : F.obj i) :
    colimitMap α (limitLeg F i x) = limitLeg F' i (α.app i x) := rfl

def MapExact {G H K : Type u} [Group G] [Group H] [Group K]
    (α : G →* H) (β : H →* K) : Prop :=
  Function.MulExact α β

def MapExactColimitMap {F' F F'' : ι ⥤ GrpCat.{u}} (α : F' ⟶ F) (β : F ⟶ F'') : Prop :=
  MapExact (G := (GrpCat.FilteredColimits.G F' : Type u))
    (K := (GrpCat.FilteredColimits.G F'' : Type u))
    (colimitMap α : (GrpCat.FilteredColimits.G F' : Type u) →*
      (GrpCat.FilteredColimits.G F : Type u))
    (colimitMap β : (GrpCat.FilteredColimits.G F : Type u) →*
      (GrpCat.FilteredColimits.G F'' : Type u))

def ColimitMapCompTrivial {F' F F'' : ι ⥤ GrpCat.{u}} (α : F' ⟶ F) (β : F ⟶ F'') : Prop :=
  ∀ x : (GrpCat.FilteredColimits.G F' : Type u),
    (colimitMap β : (GrpCat.FilteredColimits.G F : Type u) →*
      (GrpCat.FilteredColimits.G F'' : Type u))
      ((colimitMap α : (GrpCat.FilteredColimits.G F' : Type u) →*
        (GrpCat.FilteredColimits.G F : Type u)) x) = 1

/-- On a component element, the composite of the induced limit maps is the class of
`ψᵢ (φᵢ x)`. -/
theorem colimitMap_comp_apply {F' F F'' : ι ⥤ GrpCat.{u}} (α : F' ⟶ F) (β : F ⟶ F'')
    (i : ι) (x : F'.obj i) :
    (colimitMap β : (GrpCat.FilteredColimits.G F : Type u) →*
        (GrpCat.FilteredColimits.G F'' : Type u))
      ((colimitMap α : (GrpCat.FilteredColimits.G F' : Type u) →*
        (GrpCat.FilteredColimits.G F : Type u)) (limitLeg F' i x)) =
      limitLeg F'' i ((β.app i).hom ((α.app i).hom x)) := by rw [colimitMap_apply, colimitMap_apply]

def InducedExact {F' F F'' : ι ⥤ GrpCat.{u}} (α : F' ⟶ F) (β : F ⟶ F'') : Prop :=
  MapExactColimitMap α β ∧ ColimitMapCompTrivial α β

/-- The defining description of `InducedExact`: the range–kernel condition of the comparison maps
together with `(lim ψ) ∘ (lim φ) = 1`. -/
theorem inducedExact_iff {F' F F'' : ι ⥤ GrpCat.{u}} (α : F' ⟶ F) (β : F ⟶ F'') :
    InducedExact α β ↔ MapExactColimitMap α β ∧ ColimitMapCompTrivial α β :=
  Iff.rfl

def FullExact {G' G G'' : Type u} [Group G'] [Group G] [Group G'']
    (φ : G' →* G) (ψ : G →* G'') : Prop :=
  Function.MulExact φ ψ ∧ ψ.comp φ = 1

/-- The defining description of `FullExact`: exactness of `G' --φ--> G --ψ--> G''` is the
range–kernel condition together with `ψ ∘ φ = 1`. -/
theorem fullExact_iff {G' G G'' : Type u} [Group G'] [Group G] [Group G'']
    (φ : G' →* G) (ψ : G →* G'') :
    FullExact φ ψ ↔ Function.MulExact φ ψ ∧ ψ.comp φ = 1 :=
  Iff.rfl

/-- The defining equation of `MapExactColimitMap`: it is `MapExact` of the two induced limit maps on
the canonical filtered-colimit carriers. -/
theorem mapExactColimitMap_iff {F' F F'' : ι ⥤ GrpCat.{u}} (α : F' ⟶ F) (β : F ⟶ F'') :
    MapExactColimitMap α β ↔
      MapExact (G := (GrpCat.FilteredColimits.G F' : Type u))
        (K := (GrpCat.FilteredColimits.G F'' : Type u))
        (colimitMap α : (GrpCat.FilteredColimits.G F' : Type u) →*
          (GrpCat.FilteredColimits.G F : Type u))
        (colimitMap β : (GrpCat.FilteredColimits.G F : Type u) →*
          (GrpCat.FilteredColimits.G F'' : Type u)) :=
  Iff.rfl

/-- The defining equation of `MapExact`: `MapExact α β` is mathlib's `Function.MulExact α β`. -/
theorem mapExact_iff {G H K : Type u} [Group G] [Group H] [Group K]
    (α : G →* H) (β : H →* K) : MapExact α β ↔ Function.MulExact α β :=
  Iff.rfl

/-- Membership form of exactness: `MapExact α β` holds exactly when an element lies in the range of `α`
if and only if it is killed by `β`. -/
theorem mapExact_iff_forall_mem_range {G H K : Type u} [Group G] [Group H] [Group K]
    (α : G →* H) (β : H →* K) :
    MapExact α β ↔ ∀ h : H, β h = 1 ↔ ∃ g : G, α g = h := Iff.rfl

/-- Exactness gives the inclusion `ker β ⊆ range α`: every element killed by `β` is in the image of
`α`. -/
theorem mem_range_of_mapExact {G H K : Type u} [Group G] [Group H] [Group K]
    {α : G →* H} {β : H →* K} (h : MapExact α β) {k : H} (hk : β k = 1) :
    ∃ g : G, α g = k := (h k).1 hk

end

end TopGrp
