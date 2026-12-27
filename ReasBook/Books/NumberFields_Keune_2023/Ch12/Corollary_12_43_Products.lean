/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Descent
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm

@[expose] public noncomputable section
open scoped IsMulCommutative Pointwise nonZeroDivisors NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
universe u
namespace FractionalIdeal.NFSup
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L)]

set_option maxHeartbeats 1300000 in
lemma norm_formula (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    Units.map (extendedHom L (𝓞 L)).toMonoidHom (NumberField.relNorm K L I) =
      ∏ g : Gal(L/K),g • I := by
  apply Units.ext
  change extendedHom L (𝓞 L) (NumberField.relNorm K L I).val =
    (Units.coeHom _) (∏ g : Gal(L/K),g • I)
  have he : (NumberField.relNorm K L I).val =
      (relNormOfIsIntegralClosure (𝓞 K) I.val : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [NumberField.relNorm_apply,div_eq_mul_inv]; rfl
  rw [he,extendedHom_relNormOfIsIntegralClosure_eq_prod,map_prod]
  refine Finset.prod_congr rfl fun g _ => ?_
  have hh : (galRestrict (𝓞 K) K L (𝓞 L) g).toRingEquiv =
      MulSemiringAction.toRingEquiv Gal(L/K) (𝓞 L) g := by
    ext a
    exact algebraMap_galRestrict_apply (A := 𝓞 K) (K := K) (L := L) (B := 𝓞 L) g a
  change ringEquivOfRingEquiv L L (galRestrict (𝓞 K) K L (𝓞 L) g).toRingEquiv I.val = _
  rw [hh]; rfl

set_option maxHeartbeats 1300000 in
lemma norm_support (P : Set (HeightOneSpectrum (𝓞 K))) (I : idealGroupSupportedAbove L P) :
    NumberField.relNorm K L I.val ∈ idealGroupSupportedOn K P := by
  intro v hv
  obtain ⟨q,rfl⟩ := above (K := K) L v
  have h : (∏ g : Gal(L/K),g • I.val) ∈ idealGroupSupportedAbove L P :=
    (idealGroupSupportedAbove L P).prod_mem fun g _ => (g • I).property
  rw [← norm_formula] at h
  have he := h q hv
  change count L q (extendedHom L (𝓞 L) (NumberField.relNorm K L I.val).val) = 0 at he
  rw [extension_count] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (q.asIdeal.ramificationIdx_pos (𝓞 K)).ne')

set_option maxHeartbeats 1300000 in
lemma fixed (P : Set (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ p ∈ P, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (I : idealGroupSupportedOn K P) (g : Gal(L/K)) :
    g • baseExtensionToPrimesAbove L P I = baseExtensionToPrimesAbove L P I := by
  apply Subtype.ext
  apply count_ext
  intro q
  obtain ⟨w,rfl⟩ := MulAction.surjective g q
  exact (act_count g w (baseExtensionToPrimesAbove L P I).val).trans (by
    rw [unram_count P hP,unram_count P hP,
      show under (𝓞 K) (g • w) = under (𝓞 K) w from HeightOneSpectrum.ext
        (HeightOneSpectrum.under_smul (R := 𝓞 K) g w)])

end FractionalIdeal.NFSup
