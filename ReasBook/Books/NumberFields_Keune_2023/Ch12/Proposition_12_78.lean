/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Definition_12_64
public import NumberFields_Keune_2023.Ch12.Proposition_12_78_Transfer
public import NumberFields_Keune_2023.Ch12.Proposition_12_78_Acyclic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Projection

/-! # Proposition 12.38 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

section StandingSetup

variable {K : Type u} {L : Type v} [Field K] [Field L] [instAlgebraKL : Algebra K L]
variable [instIsGaloisKL : IsGalois K L] [instFiniteGalLK : Finite (Gal(L/K))]

-- The standing setup of §12.4: `L : K` is a Galois extension with finite Galois group

-- below; `include` keeps the whole standing setup in the statements, which is this chapter's
-- convention for standing hypotheses (compare `Ch12.Proposition_12_37`).
include instAlgebraKL instIsGaloisKL instFiniteGalLK

namespace GaloisModule

theorem hasDescent_of_isAcyclic (A : GaloisModule K L) (hA : A.HasTransfers)
    (hac : A.IsAcyclic) : A.HasDescent := by
  intro H
  have h := hac.smul_bijective H
  rw [← H.card_mul_index] at h
  have hinj : Function.Injective (fun x : A.obj (IntermediateField.fixedField H) => Nat.card H • x) := by
    intro x y he
    apply h.1
    change (Nat.card H * H.index) • x = (Nat.card H * H.index) • y
    simpa only [mul_nsmul] using congrArg (fun a => H.index • a) he
  constructor
  · intro x y he
    apply hinj
    have he' := congrArg (hA.transfer H).toAddMonoidHom (congrArg Subtype.val he)
    change (hA.transfer H).toAddMonoidHom (A.inclusionMap H x) =
      (hA.transfer H).toAddMonoidHom (A.inclusionMap H y) at he'
    simpa only [(hA.transfer H).comp_inclusionMap] using he'
  · intro x
    obtain ⟨y, hy⟩ := isAcyclic_card_smul_bijective A hac H |>.2 x
    refine ⟨(hA.transfer H).toAddMonoidHom y, Subtype.ext ?_⟩
    change A.inclusionMap H ((hA.transfer H).toAddMonoidHom y) = x.val
    rw [(hA.transfer H).inclusionMap_comp, A.norm_apply_fixedSubgroup H]
    exact congrArg Subtype.val hy

noncomputable def retraction (A : GaloisModule K L) (hA : A.HasTransfers) (hac : A.IsAcyclic)
    (H : Subgroup Gal(L/K)) : A.obj ⊤ →+ A.fixedSubgroup H :=
  (AddEquiv.ofBijective (Nat.card Gal(L/K) • AddMonoidHom.id (A.fixedSubgroup H))
      (IsAcyclic.smul_fixedSubgroup_bijective hac H)).symm.toAddMonoidHom.comp
    (H.index • AddMonoidHom.codRestrict
      ((A.inclusionMap H).hom.comp (hA.transfer H).toAddMonoidHom) (A.fixedSubgroup H)
      fun x ↦ (A.descentMap H ((hA.transfer H).toAddMonoidHom x)).property)

theorem retraction_apply_self (A : GaloisModule K L) (hA : A.HasTransfers) (hac : A.IsAcyclic)
    (H : Subgroup Gal(L/K)) (x : A.fixedSubgroup H) : A.retraction hA hac H x = x := by
  let e := AddEquiv.ofBijective (Nat.card Gal(L/K) • AddMonoidHom.id (A.fixedSubgroup H))
        (IsAcyclic.smul_fixedSubgroup_bijective hac H)
  apply e.injective
  change e (e.symm _) = e x
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change H.index • A.inclusionMap H ((hA.transfer H).toAddMonoidHom x) =
    Nat.card Gal(L/K) • x.val
  rw [(hA.transfer H).inclusionMap_comp, A.norm_apply_fixedSubgroup H,
    ← mul_nsmul, H.card_mul_index]

theorem exists_isCompl_iff_exists_retraction (A : GaloisModule K L) (H : Subgroup Gal(L/K)) :
    (∃ K' : AddSubgroup (A.obj ⊤), IsCompl (A.fixedSubgroup H) K') ↔
      ∃ p : A.obj ⊤ →+ A.fixedSubgroup H, ∀ x : A.fixedSubgroup H, p x = x := by
  classical
  constructor
  · rintro ⟨Q,hQ⟩
    have hc := (AddSubgroup.toIntSubmodule : AddSubgroup (A.obj ⊤) ≃o _).isCompl hQ
    exact ⟨(Submodule.projectionOnto _ _ hc).toAddMonoidHom,
      fun x => Submodule.projectionOnto_apply_left hc x⟩
  · rintro ⟨f,hf⟩
    have hc : IsCompl (A.fixedSubgroup H).toIntSubmodule (LinearMap.ker f.toIntLinearMap) :=
      LinearMap.isCompl_of_proj hf
    exact ⟨f.ker,
      (AddSubgroup.toIntSubmodule : AddSubgroup (A.obj ⊤) ≃o _).isCompl_iff.mpr hc⟩

theorem exists_isCompl_fixedSubgroup_of_isAcyclic (A : GaloisModule K L) (hA : A.HasTransfers)
    (hac : A.IsAcyclic) (H : Subgroup Gal(L/K)) :
    ∃ K' : AddSubgroup (A.obj ⊤), IsCompl (A.fixedSubgroup H) K' := by
  exact (exists_isCompl_iff_exists_retraction A H).mpr
    ⟨A.retraction hA hac H, fun x => A.retraction_apply_self hA hac H x⟩

end GaloisModule

end StandingSetup
