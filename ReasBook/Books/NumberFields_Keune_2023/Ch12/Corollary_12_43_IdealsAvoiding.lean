/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Extension
public import NumberFields_Keune_2023.Ch12.Corollary_12_39_IdealRep
public import NumberFields_Keune_2023.Ch12.Corollary_12_38_PrimesOver
public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Divisor
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FractionalIdeal.Extended

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

universe u

namespace IsDedekindDomain.HeightOneSpectrum

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [Algebra (𝓞 K) (𝓞 L)] [IsScalarTower (𝓞 K) K L] [Module.IsTorsionFree (𝓞 K) (𝓞 L)]
variable [Algebra.IsIntegral (𝓞 K) (𝓞 L)]

/-- All primes of `𝓞 L` lying above a prime in `P`. -/
def numberFieldPrimesAbove (P : Set (HeightOneSpectrum (𝓞 K))) :
    Set (HeightOneSpectrum (𝓞 L)) :=
  {q | under (𝓞 K) q ∈ P}

theorem mem_numberFieldPrimesAbove {P : Set (HeightOneSpectrum (𝓞 K))}
    {q : HeightOneSpectrum (𝓞 L)} :
    q ∈ numberFieldPrimesAbove P ↔ under (𝓞 K) q ∈ P := Iff.rfl

end IsDedekindDomain.HeightOneSpectrum

namespace FractionalIdeal

variable (L : Type u) [Field L] [NumberField L]

/-- Invertible fractional ideals whose prime exponents vanish outside `Q`. -/
def idealGroupSupportedOn (Q : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L))) :
    Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ where
  carrier :=
    {I : (FractionalIdeal (𝓞 L)⁰ L)ˣ |
      ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
        v ∉ Q → FractionalIdeal.count L v (I : FractionalIdeal (𝓞 L)⁰ L) = 0}
  one_mem' := by simpa using fun v (_ : v ∉ Q) ↦ FractionalIdeal.count_one (K := L) v
  mul_mem' := by
    rintro I J hI hJ v hv
    rw [Units.val_mul, FractionalIdeal.count_mul L v I.ne_zero J.ne_zero, hI v hv, hJ v hv,
      add_zero]
  inv_mem' := by
    rintro I hI v hv
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv L v, hI v hv, neg_zero]

theorem mem_idealGroupSupportedOn
    (Q : Set (HeightOneSpectrum (𝓞 L))) (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    I ∈ idealGroupSupportedOn L Q ↔
      ∀ q ∉ Q, FractionalIdeal.count L q (I : FractionalIdeal (𝓞 L)⁰ L) = 0 :=
  Iff.rfl

variable {K : Type u} [Field K] [NumberField K] [Algebra K L]

/-- The group `𝕀_Q(L)`, where `Q` is the full set of primes over `P`. -/
abbrev idealGroupSupportedAbove (P : Set (HeightOneSpectrum (𝓞 K))) :
    Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
  idealGroupSupportedOn L (HeightOneSpectrum.numberFieldPrimesAbove P)

section Galois

variable [FiniteDimensional K L] [IsGalois K L] [IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L)]

/-- The Galois action preserves support on the primes above `P`. -/
instance instMulDistribMulActionIdealGroupSupportedAbove (P : Set (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction Gal(L/K) (idealGroupSupportedAbove L P) where
  smul g I := ⟨g • (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ), by
    intro q hq
    let w := g⁻¹ • q
    have he : HeightOneSpectrum.under (𝓞 K) w = HeightOneSpectrum.under (𝓞 K) q :=
      HeightOneSpectrum.ext (HeightOneSpectrum.under_smul (R := 𝓞 K) g⁻¹ q)
    have hw : w ∉ HeightOneSpectrum.numberFieldPrimesAbove P := by
      rw [HeightOneSpectrum.mem_numberFieldPrimesAbove,he]; exact hq
    have h := NFSup.act_count g w I.val
    rw [show g • w = q from smul_inv_smul g q] at h
    exact h.trans (I.property w hw)⟩
  one_smul I := by
    apply Subtype.ext
    exact one_smul _ _
  mul_smul g h I := by
    apply Subtype.ext
    exact mul_smul g h (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ)
  smul_mul g I J := by
    apply Subtype.ext
    exact smul_mul' g (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) (J : (FractionalIdeal (𝓞 L)⁰ L)ˣ)
  smul_one g := by
    apply Subtype.ext
    exact smul_one g

/-- The additive form of `𝕀_Q(L)` with its Galois action. -/
def idealRepSupportedAbove (P : Set (HeightOneSpectrum (𝓞 K))) : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) ↥(idealGroupSupportedAbove L P)

end Galois

/-- Extension of ideals `I ↦ I 𝓞 L` restricted to support on `P`. -/
def baseExtensionToPrimesAbove (P : Set (HeightOneSpectrum (𝓞 K))) :
    idealGroupSupportedOn K P →* idealGroupSupportedAbove L P :=
  ((Units.map (FractionalIdeal.extendedHom L (𝓞 L)).toMonoidHom).comp
      (idealGroupSupportedOn K P).subtype).codRestrict _ (by
        intro I q hq
        change count L q (extendedHom L (𝓞 L) I.val.val) = 0
        rw [NFSup.extension_count, I.property _ hq,mul_zero])

end FractionalIdeal
