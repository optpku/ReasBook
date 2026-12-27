/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Theorem_19_68_ColimitMap
public import NumberFields_Keune_2023.Ch19.Remark_19_41_InductiveLimit
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TopGrp

noncomputable section

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

structure TopGrpSystemComp (ι : Type u) [Preorder ι] where
  /-- The first inductive system `(G'ᵢ)ᵢ`. -/
  F' : ι ⥤ GrpCat.{u}
  /-- The middle inductive system `(Gᵢ)ᵢ`. -/
  F : ι ⥤ GrpCat.{u}
  /-- The third inductive system `(G''ᵢ)ᵢ`. -/
  F'' : ι ⥤ GrpCat.{u}
  /-- The morphism `(φᵢ)ᵢ : (G'ᵢ)ᵢ ⟶ (Gᵢ)ᵢ` of inductive systems. -/
  α : F' ⟶ F
  /-- The morphism `(ψᵢ)ᵢ : (Gᵢ)ᵢ ⟶ (G''ᵢ)ᵢ` of inductive systems. -/
  β : F ⟶ F''
  /-- The topologies on the three systems of groups. -/
  topology' : ∀ i, TopologicalSpace (F'.obj i)
  topology : ∀ i, TopologicalSpace (F.obj i)
  topology'' : ∀ i, TopologicalSpace (F''.obj i)
  /-- The group operations are continuous at each stage. -/
  topologicalGroup' : ∀ i, @IsTopologicalGroup (F'.obj i) (topology' i) _
  topologicalGroup : ∀ i, @IsTopologicalGroup (F.obj i) (topology i) _
  topologicalGroup'' : ∀ i, @IsTopologicalGroup (F''.obj i) (topology'' i) _
  /-- Continuity of every transition map with respect to its stage topologies. -/
  continuousTransition : ∀ {i j : ι} (φ : i ⟶ j),
    @Continuous _ _ (topology' i) (topology' j) (F'.map φ).hom ∧
      @Continuous _ _ (topology i) (topology j) (F.map φ).hom ∧
      @Continuous _ _ (topology'' i) (topology'' j) (F''.map φ).hom
  /-- Continuity of the components of the two morphisms. -/
  continuous_α : ∀ i, @Continuous _ _ (topology' i) (topology i) (α.app i).hom
  continuous_β : ∀ i, @Continuous _ _ (topology i) (topology'' i) (β.app i).hom

namespace TopGrpSystemComp

variable (s : TopGrpSystemComp ι)

/-- The inductive limit of the middle system `(Gᵢ)ᵢ`, a filtered colimit of groups. -/
abbrev limitCarrier : Type u := GrpCat.FilteredColimits.G s.F

/-- The inductive limit map `lim φ : lim G' → lim G` induced by the morphism `α = (φᵢ)ᵢ`. -/
noncomputable def map : (GrpCat.FilteredColimits.G s.F' : Type u) →* s.limitCarrier :=
  colimitMap s.α

/-- The inductive limit map `lim ψ : lim G → lim G''` induced by the morphism `β = (ψᵢ)ᵢ`. -/
noncomputable def map' : s.limitCarrier →* (GrpCat.FilteredColimits.G s.F'' : Type u) :=
  colimitMap s.β

abbrev limitCarrier' (s : TopGrpSystemComp ι) : Type u := GrpCat.FilteredColimits.G s.F'

abbrev limitCarrier'' (s : TopGrpSystemComp ι) : Type u := GrpCat.FilteredColimits.G s.F''

def continuousComponentExact (s : TopGrpSystemComp ι) : Prop :=
  ∀ i, Function.MulExact (M := (s.F'.obj i : Type u)) (N := (s.F.obj i : Type u))
    (P := (s.F''.obj i : Type u)) (s.α.app i).hom (s.β.app i).hom

/-- The limit map `lim φ : lim G' → lim G` of the inductive limits induced by the morphism
`α = (φᵢ)ᵢ : (G'ᵢ)ᵢ ⟶ (Gᵢ)ᵢ` of inductive systems of topological groups. It sends the class of
`x : G'ᵢ` to the class of `φᵢ x`. -/
noncomputable def limitMap (s : TopGrpSystemComp ι) :
    (GrpCat.FilteredColimits.G s.F' : Type u) →* s.limitCarrier :=
  s.map

/-- The limit map `lim ψ : lim G → lim G''` of the inductive limits induced by the morphism
`β = (ψᵢ)ᵢ : (Gᵢ)ᵢ ⟶ (G''ᵢ)ᵢ` of inductive systems of topological groups. It sends the class of
`x : Gᵢ` to the class of `ψᵢ x`. -/
noncomputable def limitMap' (s : TopGrpSystemComp ι) :
    s.limitCarrier →* (GrpCat.FilteredColimits.G s.F'' : Type u) :=
  s.map'

/-- On elements represented at a stage, the induced map applies the corresponding component. -/
theorem limitMap_apply (s : TopGrpSystemComp ι) (i : ι) (x : s.F'.obj i) :
    s.limitMap (limitLeg s.F' i x) = limitLeg s.F i ((s.α.app i).hom x) :=
  colimitMap_apply s.α i x

/-- On elements represented at a stage, the induced second map applies its component. -/
theorem limitMap'_apply (s : TopGrpSystemComp ι) (i : ι) (x : s.F.obj i) :
    s.limitMap' (limitLeg s.F i x) = limitLeg s.F'' i ((s.β.app i).hom x) :=
  colimitMap_apply s.β i x

/-- The normal form of the induced limit map `lim φ` in terms of the colimit maps. -/
theorem limitMap_def (s : TopGrpSystemComp ι) : s.limitMap = colimitMap s.α := rfl

/-- The normal form of the induced limit map `lim ψ` in terms of the colimit maps. -/
theorem limitMap'_def (s : TopGrpSystemComp ι) : s.limitMap' = colimitMap s.β := rfl

def colimitComponentExact (s : TopGrpSystemComp ι) : Prop :=
  MapExact (G := (GrpCat.FilteredColimits.G s.F' : Type u))
    (K := (GrpCat.FilteredColimits.G s.F'' : Type u)) s.limitMap s.limitMap'

/-- The defining description of the exactness conclusion: `colimitComponentExact s` is mathlib's
range–kernel predicate `Function.MulExact` for the limit maps `s.limitMap`, `s.limitMap'`. -/
theorem colimitComponentExact_iff (s : TopGrpSystemComp ι) :
    colimitComponentExact s ↔
      Function.MulExact (M := (GrpCat.FilteredColimits.G s.F' : Type u))
        (N := (GrpCat.FilteredColimits.G s.F : Type u))
        (P := (GrpCat.FilteredColimits.G s.F'' : Type u)) s.limitMap s.limitMap' := Iff.rfl

/-- The composition in the induced sequence is trivial when the sequence is exact. -/
theorem limitMap'_comp_limitMap (s : TopGrpSystemComp ι)
    (h : colimitComponentExact s) (x : s.limitCarrier') :
    s.limitMap' (s.limitMap x) = 1 :=
  ((colimitComponentExact_iff s).1 h _).2 ⟨x, rfl⟩

theorem colimitComponentExact_range_mem (s : TopGrpSystemComp ι)
    (h : colimitComponentExact s) {x : s.limitCarrier} (hx : s.limitMap' x = 1) :
    ∃ y : s.limitCarrier', s.limitMap y = x :=
  ((colimitComponentExact_iff s).1 h x).1 hx

end TopGrpSystemComp

end

end TopGrp
