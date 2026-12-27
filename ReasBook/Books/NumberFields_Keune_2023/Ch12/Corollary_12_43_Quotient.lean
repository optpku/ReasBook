/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Division
public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Norm
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public noncomputable section
open scoped IsMulCommutative Pointwise nonZeroDivisors NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
universe u
namespace FractionalIdeal.NFSup
set_option backward.isDefEq.respectTransparency false

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L)]

open CategoryTheory
variable [IsCyclic Gal(L/K)] (P : Set (HeightOneSpectrum (𝓞 K)))

lemma norm_image (x : idealGroupSupportedAbove L P) :
    baseExtensionToPrimesAbove L P (idealNormBase K L P x) = ∏ g : Gal(L/K),g • x := by
  apply Subtype.ext
  change Units.map (extendedHom L (𝓞 L)).toMonoidHom (NumberField.relNorm K L x.val) =
    (idealGroupSupportedAbove L P).subtype (∏ g : Gal(L/K),g • x)
  rw [norm_formula,map_prod]
  rfl

set_option maxHeartbeats 1300000 in
lemma quotient (hP : ∀ p ∈ P, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ) :
    Nonempty ((Rep.FiniteCyclicGroup.normHomCompSub (idealRepSupportedAbove L P) σ).homology ≅
      ModuleCat.of ℤ (normCokernel K L P)) := by
  classical
  let S := Rep.FiniteCyclicGroup.normHomCompSub (idealRepSupportedAbove L P) σ
  let X := idealGroupSupportedAbove L P
  let A := LinearMap.ker S.g.hom
  let H := FixedPoints.subgroup Gal(L/K) X
  obtain ⟨e,he⟩ := baseSubgroupMulEquivUnderUnramified K L P hP
  have hf (x : A) : (show Additive X from x.val).toMul ∈ H := by
    intro g
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ g)
    apply MulAction.mem_fixedBy_zpow
    have hx := LinearMap.mem_ker.mp x.property
    change Additive.ofMul (σ • (show Additive X from x.val).toMul) - (show Additive X from x.val) = 0 at hx
    exact congrArg Additive.toMul (sub_eq_zero.mp hx)
  let b : A →+ Additive H :=
    { toFun := fun x => Additive.ofMul ⟨(show Additive X from x.val).toMul,hf x⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have bi : Function.Injective b := fun x y h =>
    Subtype.ext (congrArg (fun z : Additive H => Additive.ofMul z.toMul.val) h)
  have bs : Function.Surjective b := by
    intro y
    have hy : Additive.ofMul y.toMul.val ∈ A := by
      apply LinearMap.mem_ker.mpr
      exact sub_eq_zero.mpr (congrArg Additive.ofMul (y.toMul.property σ))
    exact ⟨⟨Additive.ofMul y.toMul.val,hy⟩,rfl⟩
  let N := idealNormBaseImage K L P
  let φ : A →ₗ[ℤ] normCokernel K L P :=
    ((MonoidHom.toAdditive (QuotientGroup.mk' N)).comp
      (e.symm.toAdditive.toAddMonoidHom.comp b)).toIntLinearMap
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective N y.toMul
    obtain ⟨x,hx⟩ := bs (Additive.ofMul (e a))
    refine ⟨x,?_⟩
    change Additive.ofMul ((QuotientGroup.mk' N) (e.symm (b x).toMul)) = _
    rw [hx,toMul_ofMul,e.symm_apply_apply,ha,ofMul_toMul]
  have im (x : X) : b (S.moduleCatToCycles (Additive.ofMul x)) =
      Additive.ofMul (e (idealNormBase K L P x)) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [toMul_ofMul,he,norm_image]
    exact congrArg Additive.toMul (norm_prod (G := Gal(L/K)) x)
  have hk : LinearMap.range S.moduleCatToCycles = LinearMap.ker φ := by
    ext z
    rw [LinearMap.mem_ker]
    change _ ↔ (QuotientGroup.mk (e.symm (b z).toMul) : _ ⧸ N) = 1
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨x,rfl⟩
      let t := (show Additive X from x).toMul
      exact ⟨t,by rw [show b (S.moduleCatToCycles x) = _ from im t,toMul_ofMul,e.symm_apply_apply]⟩
    · rintro ⟨t,ht⟩
      refine ⟨Additive.ofMul t,bi ?_⟩
      rw [im,ht,e.apply_symm_apply,ofMul_toMul]
  refine ⟨S.moduleCatHomologyIso ≪≫ ?_⟩
  change ModuleCat.of ℤ (A ⧸ LinearMap.range S.moduleCatToCycles) ≅ _
  rw [hk]
  exact (φ.quotKerEquivOfSurjective hs).toModuleIso

end FractionalIdeal.NFSup
