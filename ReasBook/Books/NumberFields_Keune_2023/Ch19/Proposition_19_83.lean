/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.Filtered.Basic

/-! # Proposition 19.63 · Keune, *Number Fields* -/

open CategoryTheory Limits

@[expose] public section
noncomputable section

universe v u

namespace ProfiniteGrp

variable {J : Type v} [SmallCategory J]

/-- The `j`-th projection `G → G_j` of the limit `G = lim←_j G_j` of a profinite diagram, as a
function on the underlying types. -/
def limitProj (F : J ⥤ ProfiniteGrp) (j : J) : ↥(limit F) → ↥(F.obj j) :=
  fun x ↦ (limitCone F).π.app j x

def SurjectiveProjections (F : J ⥤ ProfiniteGrp) : Prop :=
  ∀ j, Function.Surjective (limitProj F j)

/-- The `j`-th projection of the limit of a profinite diagram as a monoid homomorphism. -/
def limitProjHom (F : J ⥤ ProfiniteGrp) (j : J) : ↥(limit F) →* ↥(F.obj j) :=
  (((limitCone F).π.app j).hom).toMonoidHom

/-- The finite group `Gᵃᵇ = Abelianization G`, the abelianization of a finite group `G`. -/
def abIsoObj (G : FiniteGrp) : FiniteGrp :=
  @FiniteGrp.of (Abelianization ↥G) _
    (Finite.of_surjective (Abelianization.of (G := ↥G)) QuotientGroup.mk_surjective)

/-- The diagram `J ⥤ FiniteGrp` of abelianizations `j ↦ G_jᵃᵇ` of a diagram of finite groups. -/
def abIso (F : J ⥤ FiniteGrp) : J ⥤ FiniteGrp where
  obj j := abIsoObj (F.obj j)
  map {i j} f :=
    @FiniteGrp.ofHom ↥(abIsoObj (F.obj i)) ↥(abIsoObj (F.obj j)) _ _ _ _
      (Abelianization.map (ConcreteCategory.hom (F.map f) : ↥(F.obj i) →* ↥(F.obj j)))
  map_id j := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn' with
    | _ x =>
      change Abelianization.of (F.map (𝟙 j) x) = Abelianization.of x
      rw [F.map_id]
      rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn' with
    | _ x =>
      change Abelianization.of (F.map (f ≫ g) x) = Abelianization.of (F.map g (F.map f x))
      rw [F.map_comp]
      rfl

/-- A compatible thread belongs to the closure whenever elements of a nonempty set
match its value in every component of a cofiltered diagram. -/
theorem mem_closure_of_coordinate [IsCofilteredOrEmpty J] (F : J ⥤ ProfiniteGrp)
    (S : Set (limit F)) (hs : S.Nonempty) (x : limit F)
    (h : ∀ j, ∃ y ∈ S, limitProj F j y = limitProj F j x) : x ∈ closure S := by
  classical
  rcases isEmpty_or_nonempty J with he | he
  · obtain ⟨y, hy⟩ := hs
    have : x = y := limit_ext _ _ _ (fun j => isEmptyElim j)
    exact this ▸ subset_closure hy
  letI : IsCofiltered J := { nonempty := he }
  rw [mem_closure_iff]
  rintro U ⟨V, hopen, rfl⟩ hx
  obtain ⟨L, W, hW, hV⟩ := isOpen_pi_iff.mp hopen _ hx
  obtain ⟨i, hi⟩ := IsCofiltered.inf_objs_exists L
  obtain ⟨y, hy, hxy⟩ := h i
  refine ⟨y, hV ?_, hy⟩
  intro j hj
  obtain ⟨f⟩ := hi hj
  have eq : y.val j = x.val j := (y.property f).symm.trans
    ((congrArg (fun z => F.map f z) hxy).trans (x.property f))
  exact eq ▸ (hW _ hj).2

abbrev finiteDiagram (F : J ⥤ FiniteGrp.{max u v}) : J ⥤ ProfiniteGrp.{max u v} :=
  F ⋙ HasForget₂.forget₂

/-- The canonical coordinatewise quotient from the original limit. -/
def limitAbMap (F : J ⥤ FiniteGrp.{max u v}) :
    ↥(limit (finiteDiagram F)) →* ↥(limit (finiteDiagram (abIso F))) where
  toFun x := ⟨fun j => Abelianization.of (x.val j), fun {i j} f => by
    change Abelianization.of (F.map f (x.val i)) = Abelianization.of (x.val j)
    exact congrArg Abelianization.of (x.property f)⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' x y := Subtype.ext (funext fun _ => map_mul _ _ _)

theorem continuous_limitAbMap (F : J ⥤ FiniteGrp.{max u v}) : Continuous (limitAbMap F) := by
  apply continuous_induced_rng.mpr (continuous_pi _)
  intro j
  letI : DiscreteTopology ((finiteDiagram F).obj j) := ⟨rfl⟩
  have h : @Continuous ((finiteDiagram F).obj j) ((finiteDiagram (abIso F)).obj j) _ _
      (fun t => Abelianization.of t) := continuous_of_discreteTopology
  exact h.comp ((continuous_apply j).comp continuous_subtype_val)

theorem limitAbMap_surjective [IsCofilteredOrEmpty J] (F : J ⥤ FiniteGrp.{max u v})
    (hs : SurjectiveProjections (finiteDiagram F)) : Function.Surjective (limitAbMap F) := by
  intro x
  apply (isCompact_range (continuous_limitAbMap F)).isClosed.closure_subset
  refine mem_closure_of_coordinate (finiteDiagram (abIso F)) (Set.range (limitAbMap F)) ⟨_, 1, rfl⟩ x ?_
  intro j
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (x.val j : Abelianization (F.obj j))
  obtain ⟨z, hz⟩ := hs j y
  exact ⟨_, ⟨z, rfl⟩, (congrArg (fun t : F.obj j => Abelianization.of t) hz).trans hy⟩

theorem limitAbMap_ker [IsCofilteredOrEmpty J] (F : J ⥤ FiniteGrp.{max u v})
    (hs : SurjectiveProjections (finiteDiagram F)) :
    (commutator ↥(limit (finiteDiagram F))).topologicalClosure = (limitAbMap F).ker := by
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal
    · intro x hx
      apply Subtype.ext
      funext j
      exact Abelianization.commutator_subset_ker
        (Abelianization.of.comp (limitProjHom (finiteDiagram F) j)) hx
    · exact isClosed_eq (continuous_limitAbMap F) continuous_const
  · intro x hx
    apply mem_closure_of_coordinate _ _ ⟨1, one_mem _⟩
    intro j
    let p := limitProjHom (finiteDiagram F) j
    have hj : p x ∈ commutator (F.obj j) := by
      rw [← Abelianization.ker_of]
      exact congrArg (fun t : limit (finiteDiagram (abIso F)) => t.val j) (show limitAbMap F x = 1 from hx)
    have hm : (commutator _).map p = commutator (F.obj j) := by
      have hp : p.range = ⊤ := MonoidHom.range_eq_top.mpr (show Function.Surjective p from hs j)
      rw [map_commutator_eq, hp, commutator_def]
      rfl
    rw [← hm] at hj
    exact hj

noncomputable def abelianizationLimitIso [IsCofilteredOrEmpty J] (F : J ⥤ FiniteGrp.{max u v})
    (h_surj : SurjectiveProjections (F ⋙ HasForget₂.forget₂)) :
    TopologicalAbelianization ↥(limit (F ⋙ HasForget₂.forget₂)) ≃ₜ*
      ↥(limit (abIso F ⋙ HasForget₂.forget₂)) := by
  let e := QuotientGroup.liftEquiv _ (limitAbMap_surjective F h_surj) (limitAbMap_ker F h_surj)
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (continuous_limitAbMap F)
  exact { Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc with map_mul' := e.map_mul }

/-- Compatibility of `abelianizationLimitIso` with the projections: for each `j` the `j`-th
coordinate of the image of the abelianization class of `x` is the abelianization class of the
`j`-th projection `p_j x`. -/
theorem abelianizationLimitIso_hom_π [IsCofilteredOrEmpty J] (F : J ⥤ FiniteGrp.{max u v})
    (h_surj : SurjectiveProjections (F ⋙ HasForget₂.forget₂)) (j : J)
    (x : ↥(limit (F ⋙ HasForget₂.forget₂))) :
    limitProj (abIso F ⋙ HasForget₂.forget₂) j
        ((abelianizationLimitIso F h_surj) (QuotientGroup.mk x))
      = QuotientGroup.mk (limitProj (F ⋙ HasForget₂.forget₂) j x) := rfl

/-- Element-level form of the comparison isomorphism: the `j`-th coordinate of the image of an
element of the limit `G = lim←_i G_i` is the abelianization class of its `j`-th coordinate. -/
theorem abelianizationLimitIso_apply [IsCofilteredOrEmpty J] (F : J ⥤ FiniteGrp.{max u v})
    (h_surj : SurjectiveProjections (F ⋙ HasForget₂.forget₂)) (j : J)
    (x : ↥(limit (F ⋙ HasForget₂.forget₂))) :
    limitProjHom (abIso F ⋙ HasForget₂.forget₂) j ((abelianizationLimitIso F h_surj)
        (QuotientGroup.mk x)) = Abelianization.of (limitProj (F ⋙ HasForget₂.forget₂) j x) := rfl

end ProfiniteGrp
