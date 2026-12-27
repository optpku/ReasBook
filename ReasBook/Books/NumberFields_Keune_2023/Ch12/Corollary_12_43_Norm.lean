/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Products
public import NumberFields_Keune_2023.Ch12.Corollary_12_43_IdealsAvoiding
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.Unramified.Locus

@[expose] public section

noncomputable section

open scoped IsMulCommutative NumberField nonZeroDivisors
open IsDedekindDomain

namespace FractionalIdeal

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L)]

/-- If the primes of `P` are unramified, extension identifies `𝕀_P(K)`
with the invariant part of `𝕀_Q(L)`. -/
theorem baseSubgroupMulEquivUnderUnramified (P : Set (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ p ∈ P, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    ∃ e : idealGroupSupportedOn K P ≃*
        FixedPoints.subgroup Gal(L/K) (idealGroupSupportedAbove L P),
      ∀ I, (e I).val = baseExtensionToPrimesAbove L P I := by
  let f := (baseExtensionToPrimesAbove L P).codRestrict
    (FixedPoints.subgroup Gal(L/K) (idealGroupSupportedAbove L P)) (NFSup.fixed P hP)
  have hi : Function.Injective f := by
    intro I J he
    have h : baseExtensionToPrimesAbove L P I = baseExtensionToPrimesAbove L P J :=
      congrArg Subtype.val he
    apply Subtype.ext
    apply NFSup.count_ext
    intro v
    obtain ⟨q,rfl⟩ := NFSup.above (K := K) L v
    rw [← NFSup.unram_count P hP,← NFSup.unram_count P hP,h]
  have hs : Function.Surjective f := by
    intro J
    obtain ⟨I,hI⟩ := NFSup.descend P hP J.val J.property
    exact ⟨I,Subtype.ext hI⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl⟩

/-- The norm of a fractional ideal supported on the primes above `P` is supported on `P`. -/
theorem relNorm_mem_baseIdealGroup (P : Set (HeightOneSpectrum (𝓞 K)))
    (I : idealGroupSupportedAbove L P) :
    NumberField.relNorm K L I.1 ∈ idealGroupSupportedOn K P :=
  NFSup.norm_support P I

/-- The relative ideal norm from all of `𝕀_Q(L)` to `𝕀_P(K)`. -/
def idealNormBase (P : Set (HeightOneSpectrum (𝓞 K))) :
    idealGroupSupportedAbove L P →*
      idealGroupSupportedOn K P :=
  ((NumberField.relNorm K L).comp
    (idealGroupSupportedAbove L P).subtype).codRestrict
    _ (relNorm_mem_baseIdealGroup K L P)

/-- The norm image in `𝕀_P(K)` of the fractional ideals of `L` supported on `Q`. -/
abbrev idealNormBaseImage (P : Set (HeightOneSpectrum (𝓞 K))) :
    Subgroup (idealGroupSupportedOn K P) :=
  (idealNormBase K L P).range

/-- The additive group underlying the quotient of `𝕀_P(K)` by the norm image. -/
abbrev normCokernel (P : Set (HeightOneSpectrum (𝓞 K))) : Type :=
  Additive (↥(idealGroupSupportedOn K P) ⧸ idealNormBaseImage K L P)

/-- A class in the quotient is trivial precisely when its representative is in the norm image. -/
theorem normCokernel_mk_eq_zero_iff (P : Set (HeightOneSpectrum (𝓞 K)))
    (x : ↥(idealGroupSupportedOn K P)) :
    (QuotientGroup.mk x : ↥(idealGroupSupportedOn K P) ⧸
        idealNormBaseImage K L P) = 1 ↔
      x ∈ idealNormBaseImage K L P :=
  QuotientGroup.eq_one_iff (N := idealNormBaseImage K L P) x

end FractionalIdeal
