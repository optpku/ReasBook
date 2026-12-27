/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.GroupTheory.OrderOfElement

/-! # Proposition 13.50 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors Pointwise
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

/-- At an unramified prime the decomposition group has the order of the residue degree.
The generalized Frobenius belongs to that group, hence its residue-degree power is trivial. -/
private theorem generalizedFrobenius_pow_inertiaDeg (p : HeightOneSpectrum (𝓞 K))
    (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    generalizedFrobenius K L p ^ q.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  classical
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  let Q : Ideal.primesOver p.asIdeal (𝓞 L) := Classical.choice (Ideal.nonempty_primesOver p.asIdeal)
  haveI : Q.val.IsPrime := Q.property.1
  haveI : Q.val.LiesOver p.asIdeal := Q.property.2
  letI : Module.Finite ((𝓞 K) ⧸ p.asIdeal) ((𝓞 L) ⧸ Q.val) :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) ((𝓞 K) ⧸ p.asIdeal) ((𝓞 L) ⧸ Q.val)
  letI : Finite ((𝓞 K) ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  letI : Finite ((𝓞 L) ⧸ Q.val) := Module.finite_of_finite ((𝓞 K) ⧸ p.asIdeal)
  let σ := arithFrobAt (𝓞 K) Gal(L/K) Q.val
  let D := MulAction.stabilizer Gal(L/K) Q.val
  let σD : D := ⟨σ, IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) Q.val⟩
  have hcard : Nat.card D = q.asIdeal.inertiaDeg (𝓞 K) := by
    rw [Ideal.card_stabilizer_eq (G := Gal(L/K)) p.asIdeal Q.val,
      Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q.val Gal(L/K),
      hp.ramificationIdx_eq_one (show Q.val.LiesOver p.asIdeal from inferInstance), one_mul,
      Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q.asIdeal Gal(L/K)]
  have hh : σD ^ q.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  have hσ : σ ^ q.asIdeal.inertiaDeg (𝓞 K) = 1 := congrArg Subtype.val hh
  change Abelianization.of σ ^ q.asIdeal.inertiaDeg (𝓞 K) = 1
  rw [← map_pow, hσ, map_one]

theorem normSubgroup_map_le_ker (𝔪 : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (hram : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal → 𝔭.asIdeal ∣ 𝔪.finitePart)
    (hfrob : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal →
      Abelianization.of (φ (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
        generalizedFrobenius K L 𝔭) :
    (𝔪.induce L).coprimeSubgroup.map (relNorm K L) ≤ φ.ker := by
  classical
  rintro _ ⟨I,hI,rfl⟩
  change I ∈ (φ.ker.comap (relNorm K L))
  apply fractionalIdeal_mem_of_prime_factors
  intro q hq
  have hqM : ¬ q.asIdeal ∣ (𝔪.induce L).finitePart := by
    intro hd
    exact hq (hI q ((finiteExponent_pos_iff_dvd _ _).mpr hd))
  let p : HeightOneSpectrum (𝓞 K) := ⟨q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)),
    Ideal.comap_isPrime _ q.asIdeal, Ideal.IsIntegral.comap_ne_bot (𝓞 K) q.ne_bot⟩
  haveI : q.asIdeal.IsMaximal := q.isMaximal
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  haveI : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := by
    by_contra h
    apply hqM
    rw [Ideal.dvd_iff_le, induce_finitePart, Ideal.map_le_iff_le_comap]
    exact Ideal.dvd_iff_le.mp (hram p h)
  let A := Units.mk0 (q.asIdeal : FractionalIdeal (𝓞 L)⁰ L) (by simpa using q.ne_bot)
  have hnorm : relNorm K L A =
      (HeightOneSpectrum.primeIdealUnit K p) ^ q.asIdeal.inertiaDeg (𝓞 K) := by
    apply Units.ext
    rw [relNorm_coeIdeal K L q.asIdeal q.ne_bot,
      Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal p.asIdeal, FractionalIdeal.coeIdeal_pow,
      Units.val_pow_eq_pow_val]
    rfl
  change φ (relNorm K L A) = 1
  rw [hnorm, map_pow]
  have hker : Function.Injective (Abelianization.of : Gal(L/K) →* _) := by
    rw [← MonoidHom.ker_eq_bot_iff, Abelianization.ker_of]
    exact commutator_eq_bot _
  apply hker
  rw [map_pow, hfrob p hp, generalizedFrobenius_pow_inertiaDeg K L p q hp, map_one]

theorem normSubgroup_le_comap_ker (𝔪 : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (hram : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal → 𝔭.asIdeal ∣ 𝔪.finitePart)
    (hfrob : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal →
      Abelianization.of (φ (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
        generalizedFrobenius K L 𝔭) :
    𝔪.normSubgroup L ≤ φ.ker.comap 𝔪.coprimeSubgroup.subtype := by
  intro I hI
  exact normSubgroup_map_le_ker K L 𝔪 φ hram hfrob hI

theorem normHom_apply_mem_ker (𝔪 : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (hram : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal → 𝔭.asIdeal ∣ 𝔪.finitePart)
    (hfrob : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal →
      Abelianization.of (φ (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
        generalizedFrobenius K L 𝔭)
    (𝔄 : (𝔪.induce L).coprimeSubgroup) :
    φ (normHom 𝔪 L 𝔄) = 1 := by
  exact normSubgroup_map_le_ker K L 𝔪 φ hram hfrob ⟨𝔄.val,𝔄.property,rfl⟩

end Modulus

end NumberField
