/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm
public import NumberFields_Keune_2023.Ch13.Lemma_13_118
public import NumberFields_Keune_2023.Ch13.Lemma_13_119
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Proposition 14.12 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

private theorem unramifiedIn_tower_top (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 E))
    [q.asIdeal.LiesOver p.asIdeal] (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 L) q.asIdeal := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P hP hPq
  haveI : P.IsPrime := hP
  haveI : P.LiesOver q.asIdeal := hPq
  haveI : P.LiesOver p.asIdeal := Ideal.LiesOver.trans P q.asIdeal p.asIdeal
  have h := hp.ramificationIdx_eq_one (show P.LiesOver p.asIdeal from inferInstance)
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) q.asIdeal P] at h
  exact Nat.dvd_one.mp ⟨q.asIdeal.ramificationIdx (𝓞 K), by rw [mul_comm, h]⟩

private theorem unramifiedIn_tower_bot (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro q hq hqp
  haveI : q.IsPrime := hq
  haveI : q.LiesOver p.asIdeal := hqp
  have hq0 : q ≠ ⊥ := by
    intro h
    have he := hqp.over
    rw [h, Ideal.under_bot] at he
    exact p.ne_bot he
  haveI : q.IsMaximal := hq.isMaximal hq0
  obtain ⟨P,hP,hPq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q
  haveI : P.IsMaximal := hP
  haveI : P.LiesOver q := hPq
  haveI : P.LiesOver p.asIdeal := Ideal.LiesOver.trans P q p.asIdeal
  have h := hp.ramificationIdx_eq_one (show P.LiesOver p.asIdeal from inferInstance)
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) q P] at h
  exact Nat.dvd_one.mp ⟨P.ramificationIdx (𝓞 E), h.symm⟩

theorem IsFor.induce_intermediateField (𝔪 : Modulus K) (E : IntermediateField K L)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (φL : (FractionalIdeal (𝓞 E)⁰ E)ˣ →* Gal(L/E))
    (hφL : ∀ 𝔟 : (FractionalIdeal (𝓞 E)⁰ E)ˣ,
      (φL 𝔟).restrictScalars K = φ (relNorm K E 𝔟))
    (h𝔪 : 𝔪.IsFor L φ) : (𝔪.induce E).IsFor L φL := by
  constructor
  · intro q hq
    let p : HeightOneSpectrum (𝓞 K) := ⟨q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)),
      Ideal.comap_isPrime _ q.asIdeal, Ideal.IsIntegral.comap_ne_bot (𝓞 K) q.ne_bot⟩
    haveI : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    have hp : ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := fun h => hq (unramifiedIn_tower_top E p q h)
    have hd := h𝔪.1 p hp
    rw [Ideal.dvd_iff_le, induce_finitePart, Ideal.map_le_iff_le_comap]
    exact Ideal.dvd_iff_le.mp hd
  · intro I hI
    change φL I = 1
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun ((hφL I).trans
      (show φ (relNorm K E I) = 1 from h𝔪.2 (relNorm_mem_raySubgroup 𝔪 hI))) x

theorem IsFor.intermediateField (𝔪 : Modulus K) (E : IntermediateField K L)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (h𝔪 : 𝔪.IsFor L φ) :
    𝔪.IsFor E ((AlgEquiv.restrictNormalHom E).comp φ) := by
  constructor
  · intro p hp
    exact h𝔪.1 p (fun h => hp (unramifiedIn_tower_bot E p h))
  · intro I hI
    change AlgEquiv.restrictNormalHom E (φ I) = 1
    rw [show φ I = 1 from h𝔪.2 hI, map_one]

theorem IsModulusForExtension.intermediateField
    (m : Modulus K) (E : IntermediateField K L)
    (hm : ArtinAtModulus.IsModulusForExtension m L) :
    ArtinAtModulus.IsModulusForExtension (m.induce E) L ∧
      ArtinAtModulus.IsModulusForExtension m E := by
  obtain ⟨hm₀, hkill⟩ := hm
  have hmTop : ArtinAtModulus.ContainsRamifiedPrimes (m.induce E) L := by
    intro q hq
    let p : HeightOneSpectrum (𝓞 K) := ⟨q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)),
      Ideal.comap_isPrime _ q.asIdeal, Ideal.IsIntegral.comap_ne_bot (𝓞 K) q.ne_bot⟩
    haveI : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    have hp : ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal :=
      fun h => hq (unramifiedIn_tower_top E p q h)
    rw [Ideal.dvd_iff_le, induce_finitePart, Ideal.map_le_iff_le_comap]
    exact Ideal.dvd_iff_le.mp (hm₀ p hp)
  have hmBot : ArtinAtModulus.ContainsRamifiedPrimes m E := fun p hp =>
    hm₀ p (fun h => hp (unramifiedIn_tower_bot E p h))
  refine ⟨⟨hmTop, ?_⟩, ⟨hmBot, ?_⟩⟩
  · intro a ha
    have hnorm : (m.normHom E a).val ∈ m.raySubgroup := relNorm_mem_raySubgroup m ha
    have htransfer :=
      ArtinAtModulus.restrictedArtinMap_norm_of_compatible_restriction
        (K := K) (F := E) (L := L) (M := L)
        (AlgEquiv.restrictScalarsHom K)
        (fun σ x => by simp [AlgEquiv.restrictScalarsHom_apply])
        ArtinAtModulus.canonicalGeneralizedArtinMap ArtinAtModulus.canonicalGeneralizedArtinMap
        m hm₀ hmTop a
    apply AlgEquiv.restrictScalarsHom_injective K
    rw [map_one, htransfer, hkill (m.normHom E a) hnorm]
  · intro a ha
    let A : unramifiedIdealGroup K L :=
      ⟨a.val, ArtinAtModulus.coprimeSubgroup_le_unramifiedIdealGroup m hm₀ a.property⟩
    have hrestrict := canonicalArtinMap_restrict_intermediateField E A
    change ArtinAtModulus.restrictedArtinMap ArtinAtModulus.canonicalGeneralizedArtinMap m hmBot a =
      AlgEquiv.restrictNormalHom E
        (ArtinAtModulus.restrictedArtinMap ArtinAtModulus.canonicalGeneralizedArtinMap m hm₀ a) at hrestrict
    rw [hrestrict, hkill a ha, map_one]

end Modulus

end NumberField
