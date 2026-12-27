/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.Algebra.Ring.Action.Group
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Divisor

@[expose] public section

noncomputable section

open scoped nonZeroDivisors Pointwise
open IsDedekindDomain

universe u

namespace IsDedekindDomain

namespace HeightOneSpectrum

variable {G : Type u} {S : Type u} [Group G] [CommRing S] [IsDomain S] [MulSemiringAction G S]

noncomputable instance instMulActionRingAut : MulAction G (HeightOneSpectrum S) where
  smul g 𝔮 := ⟨g • 𝔮.asIdeal, (Ideal.IsPrime.smul_iff g).mpr 𝔮.isPrime, by
    intro h
    exact 𝔮.ne_bot ((MulAction.injective g) (h.trans (Ideal.smul_bot g).symm))⟩
  one_smul q := HeightOneSpectrum.ext (one_smul _ q.asIdeal)
  mul_smul g h q := HeightOneSpectrum.ext (mul_smul g h q.asIdeal)

theorem smul_asIdeal (g : G) (𝔮 : HeightOneSpectrum S) :
    (g • 𝔮).asIdeal = g • 𝔮.asIdeal :=
  rfl

noncomputable instance instDistribMulActionFinsuppRingAut :
    DistribMulAction G (HeightOneSpectrum S →₀ ℤ) :=
  Finsupp.comapDistribMulAction

end HeightOneSpectrum

end IsDedekindDomain

namespace FractionalIdeal

variable {G : Type u} {S : Type u} [Group G] [CommRing S] [IsDomain S] [MulSemiringAction G S]
variable (L : Type u) [Field L] [Algebra S L] [IsFractionRing S L]

noncomputable instance instMulDistribMulActionRingAut :
    MulDistribMulAction G (FractionalIdeal S⁰ L) where
  smul g I := ringEquivOfRingEquiv L L (MulSemiringAction.toRingEquiv G S g) I
  one_smul I := by
    have h : MulSemiringAction.toRingEquiv G S 1 = RingEquiv.refl S := by
      ext x; exact one_smul _ _
    change ringEquivOfRingEquiv L L (MulSemiringAction.toRingEquiv G S 1) I = I
    rw [h,ringEquivOfRingEquiv_refl]; rfl
  mul_smul g h I := by
    have he : MulSemiringAction.toRingEquiv G S (g*h) =
        (MulSemiringAction.toRingEquiv G S h).trans (MulSemiringAction.toRingEquiv G S g) := by
      ext x; exact mul_smul _ _ _
    change ringEquivOfRingEquiv L L (MulSemiringAction.toRingEquiv G S (g*h)) I = ringEquivOfRingEquiv L L (MulSemiringAction.toRingEquiv G S g) (ringEquivOfRingEquiv L L (MulSemiringAction.toRingEquiv G S h) I)
    rw [he,ringEquivOfRingEquiv_trans_apply L L L]
  smul_mul g := map_mul (ringEquivOfRingEquiv L L (MulSemiringAction.toRingEquiv G S g))
  smul_one g := map_one (ringEquivOfRingEquiv L L (MulSemiringAction.toRingEquiv G S g))

theorem smul_def_ringAut (g : G) (I : FractionalIdeal S⁰ L) :
    g • I = ringEquivOfRingEquiv L L (MulSemiringAction.toRingEquiv G S g) I :=
  rfl

noncomputable instance instMulDistribMulActionRingAutUnits :
    MulDistribMulAction G (FractionalIdeal S⁰ L)ˣ :=
  Units.mulDistribMulActionRight

theorem coe_smul_ringAutUnits (g : G) (I : (FractionalIdeal S⁰ L)ˣ) :
    ((g • I : (FractionalIdeal S⁰ L)ˣ) : FractionalIdeal S⁰ L) =
      g • (I : FractionalIdeal S⁰ L) :=
  rfl

end FractionalIdeal

namespace FractionalIdeal

variable {S : Type u} [CommRing S] [IsDedekindDomain S]
variable (L : Type u) [Field L] [Algebra S L] [IsFractionRing S L]

end FractionalIdeal

namespace IsDedekindDomain

namespace HeightOneSpectrum

variable {G : Type u} [Group G] {S : Type u} [CommRing S] [IsDedekindDomain S]
  [MulSemiringAction G S]
variable {R : Type u} [CommRing R] [IsDedekindDomain R] [Algebra R S] [Algebra.IsIntegral R S]
  [SMulCommClass G R S]

theorem under_smul (g : G) (𝔮 : HeightOneSpectrum S) :
    (g • 𝔮).asIdeal.under R = 𝔮.asIdeal.under R :=
  Ideal.under_smul R 𝔮.asIdeal g

end HeightOneSpectrum

end IsDedekindDomain
