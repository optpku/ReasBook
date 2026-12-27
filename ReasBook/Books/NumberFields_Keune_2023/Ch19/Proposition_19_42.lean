/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Remark_19_41_InductiveLimit
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Defs.Induced

/-! # Proposition 19.28 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TopGrp

noncomputable section

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (F : ι ⥤ GrpCat.{u}) [∀ i, TopologicalSpace (F.obj i)]
  [∀ i, IsTopologicalGroup (F.obj i)]
  (hcont : ∀ ⦃i j : ι⦄ (f : i ⟶ j), Continuous (F.map f))

def limitLegHom (i : ι) : F.obj i →ₜ* GrpCat.FilteredColimits.G F :=
  { ((GrpCat.FilteredColimits.colimitCocone F).ι.app i).hom with
    continuous_toFun := continuous_limitLeg F i }

@[simp]
theorem limitLegHom_apply (i : ι) (x : F.obj i) :
    limitLegHom F i x = limitLeg F i x := rfl

@[simp]
theorem limitLegHom_naturality ⦃i j : ι⦄ (f : i ⟶ j) (x : F.obj i) :
    limitLegHom F j ((F.map f).hom x) = limitLegHom F i x :=
  ConcreteCategory.congr_hom ((GrpCat.FilteredColimits.colimitCocone F).w f) x

def setCoconeTypes : (F ⋙ forget GrpCat).CoconeTypes where
  pt := (F ⋙ forget GrpCat).ColimitType
  ι i x := (F ⋙ forget GrpCat).ιColimitType i x
  ι_naturality {i j} f := by
    funext x
    exact (F ⋙ forget GrpCat).ιColimitType_map f x

def underlyingSetEquiv : GrpCat.FilteredColimits.G F ≃ (F ⋙ forget GrpCat).ColimitType := by
  exact Equiv.refl _

@[simp]
theorem underlyingSetEquiv_apply (i : ι) (x : F.obj i) :
    underlyingSetEquiv F (limitLeg F i x) = (F ⋙ forget GrpCat).ιColimitType i x :=
  rfl

def underlyingSpaces : ι ⥤ TopCat.{u} where
  obj i := TopCat.of (F.obj i)
  map f := TopCat.ofHom ⟨(F.map f).hom, hcont f⟩

def underlyingSpacesCocone : Cocone (underlyingSpaces F hcont) where
  pt := TopCat.of (↥(GrpCat.FilteredColimits.G F))
  ι :=
    { app i := TopCat.ofHom ⟨limitLeg F i, continuous_limitLeg F i⟩
      naturality {i j} f := by
        ext x
        exact ConcreteCategory.congr_hom ((GrpCat.FilteredColimits.colimitCocone F).w f) x }

theorem isOpen_iff_underlyingColimit (U : Set (GrpCat.FilteredColimits.G F)) :
    IsOpen U ↔ ∀ i, IsOpen (limitLeg F i ⁻¹' U) := by
  change (@IsOpen _ (limitTopology F) U) ↔ ∀ i, IsOpen (limitLeg F i ⁻¹' U)
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem existsUnique_topologicalColimit_extension
    ⦃N : Type u⦄ [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (φ : ∀ i, F.obj i →ₜ* N)
    (hφ : ∀ ⦃i j : ι⦄ (f : i ⟶ j) (x : F.obj i),
      φ j ((F.map f).hom x) = φ i x) :
    ∃! Φ : GrpCat.FilteredColimits.G F →ₜ* N, ∀ i, Φ.comp (limitLegHom F i) = φ i := by
  have hopen := isOpen_iff_underlyingColimit (F := F)
  let c : CategoryTheory.Limits.Cocone F :=
    { pt := GrpCat.of N
      ι :=
        { app := fun i => GrpCat.ofHom (φ i).toMonoidHom
          naturality := by
            intro i j f
            ext x
            change φ j ((F.map f).hom x) = φ i x
            exact hφ f x } }
  let hc := GrpCat.FilteredColimits.colimitCoconeIsColimit F
  let d := hc.desc c
  let d' : GrpCat.FilteredColimits.G F →* N := d.hom
  have hd (i : ι) (x : F.obj i) : d' (limitLeg F i x) = φ i x := by
    exact congrArg (fun k : F.obj i ⟶ GrpCat.of N => k.hom x) (hc.fac c i)
  have hcontD : Continuous (fun x : GrpCat.FilteredColimits.G F => d' x) := by
    apply (continuous_def (f := fun x : GrpCat.FilteredColimits.G F => d' x)).2
    intro U hU
    apply (hopen _).2
    intro i
    change IsOpen ((fun x : F.obj i => d' (limitLeg F i x)) ⁻¹' U)
    rw [show (fun x : F.obj i => d' (limitLeg F i x)) = (φ i : F.obj i → N) from funext (hd i)]
    exact (φ i).continuous.isOpen_preimage U hU
  let Φ : GrpCat.FilteredColimits.G F →ₜ* N := ⟨d', hcontD⟩
  refine ⟨Φ, ?_, ?_⟩
  · intro i
    apply DFunLike.ext
    intro x
    exact hd i x
  · intro Ψ hΨ
    let e : (GrpCat.FilteredColimits.colimitCocone F).pt ⟶ GrpCat.of N :=
      GrpCat.ofHom Ψ.toMonoidHom
    have he : e = d := by
      apply hc.hom_ext
      intro i
      refine Eq.trans ?_ (hc.fac c i).symm
      ext x
      change Ψ (limitLeg F i x) = φ i x
      exact DFunLike.congr_fun (hΨ i) x
    apply DFunLike.ext
    intro x
    change Ψ x = d' x
    exact congrArg (fun k : (GrpCat.FilteredColimits.colimitCocone F).pt ⟶ GrpCat.of N => k.hom x) he

theorem topologicalColimit_extension_unique
    ⦃N : Type u⦄ [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (φ : ∀ i, F.obj i →ₜ* N)
    (Φ Ψ : GrpCat.FilteredColimits.G F →ₜ* N)
    (hΦ : ∀ i, Φ.comp (limitLegHom F i) = φ i)
    (hΨ : ∀ i, Ψ.comp (limitLegHom F i) = φ i) :
    Φ = Ψ := by
  have h (i) (y : F.obj i) : Φ (limitLeg F i y) = Ψ (limitLeg F i y) := by
    have h₁ := DFunLike.congr_fun (hΦ i) y
    have h₂ := DFunLike.congr_fun (hΨ i) y
    exact h₁.trans h₂.symm
  ext x
  let hc := GrpCat.FilteredColimits.colimitCoconeIsColimit F
  let p : (GrpCat.FilteredColimits.colimitCocone F).pt ⟶ GrpCat.of N := GrpCat.ofHom Φ.toMonoidHom
  let q : (GrpCat.FilteredColimits.colimitCocone F).pt ⟶ GrpCat.of N := GrpCat.ofHom Ψ.toMonoidHom
  have hpq : p = q := by
    apply hc.hom_ext
    intro i
    ext y
    exact h i y
  exact congrArg (fun k : (GrpCat.FilteredColimits.colimitCocone F).pt ⟶ GrpCat.of N => k.hom x) hpq

noncomputable def colimitTypeHomeomorph :
    GrpCat.FilteredColimits.G F ≃ₜ (underlyingSpacesCocone F hcont).pt := by
  exact Homeomorph.refl _

@[simp]
theorem colimitTypeHomeomorph_apply (x : GrpCat.FilteredColimits.G F) :
    colimitTypeHomeomorph F hcont x = underlyingSetEquiv F x := rfl

end

end TopGrp
