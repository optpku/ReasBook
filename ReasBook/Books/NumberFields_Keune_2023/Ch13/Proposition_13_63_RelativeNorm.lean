/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import Mathlib.Data.Complex.BigOperators
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import NumberFields_Keune_2023.Ch13.Lemma_13_18
public import NumberFields_Keune_2023.Ch13.Proposition_13_19_ResidueReduction
public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

open scoped NumberField nonZeroDivisors ComplexConjugate
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

section Norm

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

omit [FiniteDimensional K L] in
private theorem norm_den_nonzero (a : (𝓞 L)⁰) :
    (Ideal.relNorm (𝓞 K) (Ideal.span {(a : 𝓞 L)}) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  rw [FractionalIdeal.coeIdeal_ne_zero, ne_eq, Ideal.relNorm_eq_bot_iff, Ideal.span_singleton_eq_bot]
  exact nonZeroDivisors.coe_ne_zero a

private theorem norm_div_eq {I : FractionalIdeal (𝓞 L)⁰ L} (a : (𝓞 L)⁰) (I₀ : Ideal (𝓞 L))
    (h : (Ideal.span {(a : 𝓞 L)} : FractionalIdeal (𝓞 L)⁰ L) * I = I₀) :
    (Ideal.relNorm (𝓞 K) I.num : FractionalIdeal (𝓞 K)⁰ K) /
      (Ideal.relNorm (𝓞 K) (Ideal.span {(I.den : 𝓞 L)}) : FractionalIdeal (𝓞 K)⁰ K) =
    (Ideal.relNorm (𝓞 K) I₀ : FractionalIdeal (𝓞 K)⁰ K) /
      (Ideal.relNorm (𝓞 K) (Ideal.span {(a : 𝓞 L)}) : FractionalIdeal (𝓞 K)⁰ K) := by
  have hden : (Ideal.span {(I.den : 𝓞 L)} : FractionalIdeal (𝓞 L)⁰ L) * I = I.num := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact I.den_mul_self_eq_num'
  have hm : Ideal.span {(a : 𝓞 L)} * I.num = Ideal.span {(I.den : 𝓞 L)} * I₀ := by
    apply FractionalIdeal.coeIdeal_injective (K := L)
    change ((Ideal.span {(a : 𝓞 L)} * I.num : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) =
      ((Ideal.span {(I.den : 𝓞 L)} * I₀ : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, ← hden, ← h]
    ac_rfl
  have e := congrArg (Ideal.relNorm (𝓞 K)) hm
  rw [map_mul, map_mul] at e
  apply (div_eq_div_iff (norm_den_nonzero K L I.den) (norm_den_nonzero K L a)).2
  have ee := congrArg (fun J : Ideal (𝓞 K) => (J : FractionalIdeal (𝓞 K)⁰ K)) e
  simpa only [FractionalIdeal.coeIdeal_mul, mul_comm] using ee

end Norm

noncomputable def relNorm (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] :
    (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  toFun I := Units.mk0 ((Ideal.relNorm (𝓞 K) I.val.num : FractionalIdeal (𝓞 K)⁰ K) /
    (Ideal.relNorm (𝓞 K) (Ideal.span {(I.val.den : 𝓞 L)}) : FractionalIdeal (𝓞 K)⁰ K)) (by
      apply div_ne_zero _ (norm_den_nonzero K L I.val.den)
      rw [FractionalIdeal.coeIdeal_ne_zero, ne_eq, Ideal.relNorm_eq_bot_iff]
      intro h
      apply I.ne_zero
      have hh := I.val.den_mul_self_eq_num'
      rw [h, FractionalIdeal.coeIdeal_bot] at hh
      exact (mul_eq_zero.mp hh).resolve_left
        (FractionalIdeal.spanSingleton_ne_zero_iff.2
          ((by simpa using (nonZeroDivisors.coe_ne_zero I.val.den)))))
  map_one' := by
    apply Units.ext
    change _ / _ = 1
    rw [norm_div_eq K L 1 ⊤ (by simp)]
    simp
  map_mul' I J := by
    apply Units.ext
    change _ / _ = (_ / _) * (_ / _)
    rw [norm_div_eq K L (I.val.den * J.val.den) (I.val.num * J.val.num) (by
      rw [Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]
      rw [Units.val_mul, ← I.val.den_mul_self_eq_num', ← J.val.den_mul_self_eq_num',
        ← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_span_singleton]
      ac_rfl), Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton, map_mul, map_mul,
      FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, div_mul_div_comm]

theorem relNorm_apply (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    (relNorm K L I : FractionalIdeal (𝓞 K)⁰ K) =
      (Ideal.relNorm (𝓞 K) I.val.num : FractionalIdeal (𝓞 K)⁰ K) /
        (Ideal.relNorm (𝓞 K) (Ideal.span {(I.val.den : 𝓞 L)}) :
          FractionalIdeal (𝓞 K)⁰ K) := rfl

/-- The norm on nonzero integral ideals is the relative ideal norm. -/
theorem relNorm_coeIdeal (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (I : Ideal (𝓞 L)) (hI : I ≠ ⊥) :
    (relNorm K L (Units.mk0 (I : FractionalIdeal (𝓞 L)⁰ L)
      (by simpa using hI)) : FractionalIdeal (𝓞 K)⁰ K) =
      (Ideal.relNorm (𝓞 K) I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [relNorm_apply, norm_div_eq K L 1 I (by simp)]
  simp

/-- Relative norm carries the principal fractional ideal of a nonzero element to that of its
field norm. -/
theorem relNorm_toPrincipalIdeal (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] (x : Lˣ) :
    relNorm K L (toPrincipalIdeal (𝓞 L) L x) =
      toPrincipalIdeal (𝓞 K) K (Units.map (Algebra.norm K) x) := by
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective (𝓞 L) (x : L)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by
    intro h
    exact x.ne_zero (by simpa [h] using hx.symm)
  let A := Units.mk0 (Ideal.span {a} : FractionalIdeal (𝓞 L)⁰ L)
    (FractionalIdeal.coeIdeal_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr ha))
  let B := Units.mk0 (Ideal.span {b} : FractionalIdeal (𝓞 L)⁰ L)
    (FractionalIdeal.coeIdeal_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr hb0))
  have hab : toPrincipalIdeal (𝓞 L) L x = A * B⁻¹ := by
    apply Units.ext
    rw [coe_toPrincipalIdeal, Units.val_mul, Units.val_inv_eq_inv_val]
    change _ = (Ideal.span {a} : FractionalIdeal (𝓞 L)⁰ L) *
      (Ideal.span {b} : FractionalIdeal (𝓞 L)⁰ L)⁻¹
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      ← div_eq_mul_inv, FractionalIdeal.spanSingleton_div_spanSingleton, hx]
  rw [hab, map_mul, map_inv]
  apply Units.ext
  rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal,
    relNorm_coeIdeal K L _ (Ideal.span_singleton_eq_bot.not.mpr ha),
    relNorm_coeIdeal K L _ (Ideal.span_singleton_eq_bot.not.mpr hb0),
    Ideal.relNorm_singleton, Ideal.relNorm_singleton, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.coeIdeal_span_singleton, ← div_eq_mul_inv, FractionalIdeal.spanSingleton_div_spanSingleton,
    Algebra.algebraMap_intNorm (L := L), Algebra.algebraMap_intNorm (L := L)]
  congr 1
  change Algebra.norm K (a : L) / Algebra.norm K (b : L) = Algebra.norm K (x : L)
  rw [← hx]
  simp only [div_eq_mul_inv, map_mul, Algebra.norm_inv]

/-- Reduction of any subgroup-membership assertion about fractional ideals to their prime-power
factorization, using only primes occurring with nonzero exponent. -/
theorem fractionalIdeal_mem_of_prime_factors {F : Type u} [Field F] [NumberField F]
    (S : Subgroup (FractionalIdeal (𝓞 F)⁰ F)ˣ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (h : ∀ q : HeightOneSpectrum (𝓞 F), FractionalIdeal.count F q I.val ≠ 0 →
      Units.mk0 (q.asIdeal : FractionalIdeal (𝓞 F)⁰ F) (by simpa using q.ne_bot) ∈ S) :
    I ∈ S := by
  classical
  let s := (FractionalIdeal.finite_factors I.val).toFinset
  have hfac : I = ∏ q ∈ s,
      (Units.mk0 (q.asIdeal : FractionalIdeal (𝓞 F)⁰ F) (by simpa using q.ne_bot)) ^
        FractionalIdeal.count F q I.val := by
    apply Units.ext
    change I.val = (Units.coeHom _) (∏ q ∈ s, _)
    rw [map_prod]
    simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rw [← finprod_eq_finsetProd_of_mulSupport_subset]
    · exact (FractionalIdeal.finprod_heightOneSpectrum_factorization' F I.ne_zero).symm
    · intro q hq
      apply (FractionalIdeal.finite_factors I.val).mem_toFinset.mpr
      intro hn
      change FractionalIdeal.count F q I.val = 0 at hn
      exact hq (by simp [hn])
  rw [hfac]
  exact S.prod_mem fun q hq => S.zpow_mem (h q
    ((FractionalIdeal.finite_factors I.val).mem_toFinset.mp hq)) _

/-- Transitivity of the relative norm on fractional ideals. -/
theorem relNorm_tower (K L M : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [FiniteDimensional K L] [FiniteDimensional L M]
    [FiniteDimensional K M] (I : (FractionalIdeal (𝓞 M)⁰ M)ˣ) :
    relNorm K M I = relNorm K L (relNorm L M I) := by
  change I ∈ MonoidHom.eqLocus (relNorm K M) ((relNorm K L).comp (relNorm L M))
  apply fractionalIdeal_mem_of_prime_factors
  intro q _
  let A := Units.mk0 (q.asIdeal : FractionalIdeal (𝓞 M)⁰ M) (by simpa using q.ne_bot)
  let B := Units.mk0 (Ideal.relNorm (𝓞 L) q.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
    (by rw [FractionalIdeal.coeIdeal_ne_zero, ne_eq, Ideal.relNorm_eq_bot_iff]; exact q.ne_bot)
  have hB : relNorm L M A = B := Units.ext (relNorm_coeIdeal L M _ q.ne_bot)
  change relNorm K M A = relNorm K L (relNorm L M A)
  rw [hB]
  apply Units.ext
  rw [relNorm_coeIdeal K M _ q.ne_bot, relNorm_coeIdeal K L _
      (Ideal.relNorm_eq_bot_iff.not.mpr q.ne_bot), Ideal.relNorm_relNorm]

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def induce (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L] : Modulus L where
  finitePart := 𝔪.finitePart.map (algebraMap (𝓞 K) (𝓞 L))
  finitePart_ne_bot := by
    intro h
    exact 𝔪.finitePart_ne_bot ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).mp h)
  infinitePart := ⋃ v ∈ 𝔪.infinitePart, InfinitePlace.placesOver L v

/-- The finite part of the modulus of `L` induced by `𝔪` is `𝔪₀ 𝓞 L`, the extension of the
finite part of `𝔪` to the ring of integers of `L`. -/
@[simp]
theorem induce_finitePart (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] : (𝔪.induce L).finitePart = 𝔪.finitePart.map (algebraMap (𝓞 K) (𝓞 L)) := rfl

/-- The infinite part of the modulus of `L` induced by `𝔪` is the union of the sets of infinite
places of `L` above the infinite places contained in `𝔪_∞`. -/
@[simp]
theorem induce_infinitePart (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] :
    (𝔪.induce L).infinitePart = ⋃ v ∈ 𝔪.infinitePart, InfinitePlace.placesOver L v := rfl

/-- Membership in the infinite part of the modulus of `L` induced by `𝔪`: an infinite place `w` of
`L` belongs to it exactly when `w` lies above an infinite place of `K` contained in `𝔪_∞`. -/
theorem mem_induce_infinitePart (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] {w : InfinitePlace L} :
    w ∈ (𝔪.induce L).infinitePart ↔ ∃ v ∈ 𝔪.infinitePart, w.1.LiesOver v.1 := by simp [induce, InfinitePlace.placesOver]

/-- A prime occurs in the finite part exactly when it divides that ideal. -/
theorem finiteExponent_pos_iff_dvd (m : Modulus K) (q : HeightOneSpectrum (𝓞 K)) :
    0 < m.finiteExponent q ↔ q.asIdeal ∣ m.finitePart := by
  classical
  rw [Nat.pos_iff_ne_zero, finiteExponent]
  exact Associates.count_ne_zero_iff_dvd m.finitePart_ne_bot q.irreducible

/-- An integral ideal is in the coprime fractional ideal subgroup if it is coprime to the
finite part of the modulus. -/
theorem coeIdeal_mem_coprime_of_isCoprime (m : Modulus K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hc : IsCoprime I m.finitePart) :
    Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (by simpa using hI) ∈ m.coprimeSubgroup := by
  classical
  intro q hq
  change FractionalIdeal.count K q (I : FractionalIdeal (𝓞 K)⁰ K) = 0
  rw [FractionalIdeal.count_coe _ _ hI, Nat.cast_eq_zero]
  by_contra hqI
  have hqM : m.finitePart ≤ q.asIdeal :=
    Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd m q).mp hq)
  have hqN : I ≤ q.asIdeal :=
    Ideal.dvd_iff_le.mp ((Associates.count_ne_zero_iff_dvd hI q.irreducible).mp hqI)
  exact q.isPrime.ne_top (top_unique (hc.sup_eq ▸ sup_le hqN hqM))

section NumberField

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

theorem relNorm_mem_coprimeSubgroup (𝔪 : Modulus K) {I : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    (hI : I ∈ (𝔪.induce L).coprimeSubgroup) : relNorm K L I ∈ 𝔪.coprimeSubgroup := by
  classical
  apply fractionalIdeal_mem_of_prime_factors
    (𝔪.coprimeSubgroup.comap (relNorm K L)) I
  intro q hq
  have hqM : ¬ q.asIdeal ∣ (𝔪.induce L).finitePart := by
    intro hd
    exact hq (hI q ((finiteExponent_pos_iff_dvd _ _).mpr hd))
  let p : HeightOneSpectrum (𝓞 K) := ⟨q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)),
    Ideal.comap_isPrime _ q.asIdeal, Ideal.IsIntegral.comap_ne_bot (𝓞 K) q.ne_bot⟩
  haveI : q.asIdeal.IsMaximal := q.isMaximal
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  haveI : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let A := Units.mk0 (q.asIdeal : FractionalIdeal (𝓞 L)⁰ L) (by simpa using q.ne_bot)
  have hnorm : ((relNorm K L) A : FractionalIdeal (𝓞 K)⁰ K) =
      (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ q.asIdeal.inertiaDeg (𝓞 K) := by
    rw [relNorm_coeIdeal K L q.asIdeal q.ne_bot,
      Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal p.asIdeal, FractionalIdeal.coeIdeal_pow]
  change relNorm K L A ∈ 𝔪.coprimeSubgroup
  intro v hv
  rw [hnorm, ← zpow_natCast, FractionalIdeal.count_zpow]
  have hne : p ≠ v := by
    intro heq
    apply hqM
    rw [Ideal.dvd_iff_le, induce_finitePart, Ideal.map_le_iff_le_comap]
    change 𝔪.finitePart ≤ p.asIdeal
    rw [heq]
    exact Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd _ _).mp hv)
  rw [FractionalIdeal.count_maximal_coprime K v hne, mul_zero]

theorem map_relNorm_coprimeSubgroup_le (𝔪 : Modulus K) :
    (𝔪.induce L).coprimeSubgroup.map (relNorm K L) ≤ 𝔪.coprimeSubgroup := by
  rintro _ ⟨I, hI, rfl⟩
  exact relNorm_mem_coprimeSubgroup 𝔪 hI

/-- Norms of algebraic integers congruent to one modulo the extended ideal also are congruent
to one modulo the original ideal. This follows by reducing the product of all embeddings
modulo the ideal extended to the ring of integers of an algebraic closure. -/
private theorem intNorm_sub_one_mem (I : Ideal (𝓞 K)) (x : 𝓞 L)
    (hx : x - 1 ∈ I.map (algebraMap (𝓞 K) (𝓞 L))) :
    Algebra.intNorm (𝓞 K) (𝓞 L) x - 1 ∈ I := by
  classical
  let F := AlgebraicClosure K
  let J := I.map (algebraMap (𝓞 K) (𝓞 F))
  have hmap (σ : L →ₐ[K] F) :
      RingOfIntegers.mapAlgHom σ x - 1 ∈ J := by
    have H := Ideal.mem_map_of_mem (RingOfIntegers.mapAlgHom σ).toRingHom hx
    have he : (RingOfIntegers.mapAlgHom σ).toRingHom.comp (algebraMap (𝓞 K) (𝓞 L)) =
        algebraMap (𝓞 K) (𝓞 F) := RingHom.ext fun y => (RingOfIntegers.mapAlgHom σ).commutes y
    rwa [map_sub, map_one, Ideal.map_map, he] at H
  have hprod : algebraMap (𝓞 K) (𝓞 F) (Algebra.intNorm (𝓞 K) (𝓞 L) x) =
      ∏ σ : L →ₐ[K] F, RingOfIntegers.mapAlgHom σ x := by
    apply RingOfIntegers.coe_injective
    rw [map_prod, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 K) K F, Algebra.algebraMap_intNorm (L := L)]
    change algebraMap K F (Algebra.norm K (x : L)) = ∏ σ : L →ₐ[K] F, σ (x : L)
    exact Algebra.norm_eq_prod_embeddings K F (x : L)
  have hquot (σ : L →ₐ[K] F) :
      Ideal.Quotient.mk J (RingOfIntegers.mapAlgHom σ x) = 1 := by
    simpa only [map_sub, map_one, sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr (hmap σ)
  have hprodJ : Ideal.Quotient.mk J (algebraMap (𝓞 K) (𝓞 F)
      (Algebra.intNorm (𝓞 K) (𝓞 L) x)) = 1 := by
    rw [hprod, map_prod]
    simp [hquot]
  have hmem : algebraMap (𝓞 K) (𝓞 F)
      (Algebra.intNorm (𝓞 K) (𝓞 L) x - 1) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_one, map_sub, map_one, hprodJ, sub_self]
  haveI : Module.Flat (𝓞 K) (𝓞 F) := inferInstance
  rwa [← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] at hmem

theorem normUnit_congruence_core (𝔪 : Modulus K) {α : Lˣ}
    (hα : (𝔪.induce L).unitCongruentOneModuloFinitePart α) :
    𝔪.unitCongruentOneModuloFinitePart ((Units.map (Algebra.norm K)) α) := by
  classical
  intro p hp
  let m := 𝔪.induce L
  have htop : 𝔪.finitePart ≠ ⊤ := by
    intro ht
    have hd := (finiteExponent_pos_iff_dvd 𝔪 p).mp hp
    rw [ht, Ideal.dvd_iff_le, top_le_iff] at hd
    exact p.isPrime.ne_top hd
  have hm : m.finitePart ≠ ⊤ := by
    change 𝔪.finitePart.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊤
    intro he
    have hc := Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 L) 𝔪.finitePart
    rw [he, Ideal.comap_top] at hc
    exact htop hc.symm
  obtain ⟨a,b,hab,hb⟩ := exists_integralNumerator m
    ⟨α, m.oneModSubgroupFinitePart_le_primeToSubgroup
      ((mem_oneModSubgroupFinitePart_iff m).mpr hα)⟩
  change (α : L) * (b : L) = (a : L) at hab
  have hbmem : b - 1 ∈ m.finitePart := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, hb, map_one, sub_self])
  have habmem : a - b ∈ m.finitePart := by
    apply (mem_finitePart_iff_valuations m _).mpr
    intro q hq
    rw [← q.valuation_of_algebraMap (K := L)]
    change q.valuation L ((a : L) - (b : L)) ≤ _
    rw [← hab, ← sub_one_mul, map_mul, q.valuation_of_algebraMap]
    calc
      _ ≤ q.valuation L ((α : L) - 1) * 1 := mul_le_mul_right (q.intValuation_le_one b) _
      _ ≤ _ := by simpa using hα q hq
  have hamem : a - 1 ∈ m.finitePart := by
    convert m.finitePart.add_mem habmem hbmem using 1
    ring
  have hNa := intNorm_sub_one_mem (K := K) 𝔪.finitePart a hamem
  have hNb := intNorm_sub_one_mem (K := K) 𝔪.finitePart b hbmem
  let A := Algebra.intNorm (𝓞 K) (𝓞 L) a
  let B := Algebra.intNorm (𝓞 K) (𝓞 L) b
  have hAB : A - B ∈ 𝔪.finitePart := by
    convert 𝔪.finitePart.sub_mem hNa hNb using 1
    ring
  have hB : p.intValuation B = 1 := by
    have hB1 := (mem_finitePart_iff_valuations 𝔪 (B - 1)).mp hNb p hp
    have hlt : p.intValuation (B - 1) < 1 := by
      apply lt_of_le_of_lt hB1
      change WithZero.exp (-(𝔪.finiteExponent p : ℤ)) < WithZero.exp (0 : ℤ)
      rw [WithZero.exp_lt_exp]
      omega
    apply le_antisymm (p.intValuation_le_one B)
    by_contra! h
    have hh := (p.intValuation).map_add B (-(B - 1))
    rw [show B + -(B - 1) = 1 by ring, map_one, Valuation.map_neg] at hh
    exact (not_lt_of_ge hh) (max_lt h hlt)
  have hN : Algebra.norm K (α : L) * (B : K) = (A : K) := by
    simpa only [A, B, Algebra.algebraMap_intNorm (L := L), map_mul] using
      congrArg (Algebra.norm K) hab
  have hid : (Algebra.norm K (α : L) - 1) * (B : K) = (A : K) - (B : K) := by rw [sub_mul, hN, one_mul]
  have hV := (mem_finitePart_iff_valuations 𝔪 (A - B)).mp hAB p hp
  rw [← p.valuation_of_algebraMap (K := K)] at hV
  change p.valuation K ((A : K) - (B : K)) ≤ _ at hV
  rw [← hid, map_mul, p.valuation_of_algebraMap, hB, mul_one] at hV
  exact hV

theorem normUnit_realPos_core (𝔪 : Modulus K) {α : Lˣ}
    (hα : ∀ w ∈ (𝔪.induce L).infinitePart, ∀ hw : w.IsReal,
      0 < w.embedding_of_isReal hw (α : L)) :
    ∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal,
      0 < v.embedding_of_isReal hv (((Units.map (Algebra.norm K)) α : Kˣ) : K) := by
  classical
  intro v hvM hv
  letI : Algebra K ℂ := v.embedding.toAlgebra
  let c (σ : L →ₐ[K] ℂ) : L →ₐ[K] ℂ :=
    { toRingHom := ComplexEmbedding.conjugate σ.toRingHom
      commutes' x := by
        change conj (σ (algebraMap K L x)) = v.embedding x
        rw [σ.commutes]
        change conj (v.embedding x) = v.embedding x
        exact RingHom.congr_fun (InfinitePlace.conjugate_embedding_eq_of_isReal hv) x }
  let f (σ : L →ₐ[K] ℂ) := σ (α : L) / (‖σ (α : L)‖ : ℂ)
  have hnon (σ : L →ₐ[K] ℂ) : σ (α : L) ≠ 0 := by
    intro hz
    exact α.ne_zero (σ.injective (by simpa using hz))
  have hf (σ : L →ₐ[K] ℂ) : f σ * f (c σ) = 1 := by
    change (σ (α : L) / (‖σ (α : L)‖ : ℂ)) *
      (conj (σ (α : L)) / (‖conj (σ (α : L))‖ : ℂ)) = 1
    rw [Complex.norm_conj, div_mul_div_comm, Complex.mul_conj']
    have hn : (‖σ (α : L)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hnon σ)
    rw [pow_two, div_self (mul_ne_zero hn hn)]
  have hfixed (σ : L →ₐ[K] ℂ) (hc : c σ = σ) : f σ = 1 := by
    let w := InfinitePlace.mk σ.toRingHom
    have hr : ComplexEmbedding.IsReal σ.toRingHom :=
      ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom hc)
    have hwr : w.IsReal := ⟨_,hr,rfl⟩
    haveI : ComplexEmbedding.LiesOver σ.toRingHom v.embedding := ⟨by
      ext x
      exact σ.commutes x⟩
    have hvl : (InfinitePlace.mk σ.toRingHom).1.LiesOver v.1 := by
      rw [← InfinitePlace.mk_embedding v]
      infer_instance
    have hw : w ∈ (𝔪.induce L).infinitePart :=
      (mem_induce_infinitePart 𝔪 L).mpr ⟨v, hvM, hvl⟩
    have hpos := hα w hw hwr
    have he : σ (α : L) = (w.embedding_of_isReal hwr (α : L) : ℂ) := by
      rw [InfinitePlace.embedding_of_isReal_apply]
      exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal hr).symm _
    dsimp [f]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_self (by exact_mod_cast hpos.ne')
  have hp : ∏ σ : L →ₐ[K] ℂ, f σ = 1 := by
    apply Finset.prod_ninvolution c hf (fun σ h => fun he => h (hfixed σ he))
      (fun _ => Finset.mem_univ _)
    intro σ
    ext x
    exact star_star _
  have hmul : (∏ σ : L →ₐ[K] ℂ, σ (α : L)) =
      ∏ σ : L →ₐ[K] ℂ, (‖σ (α : L)‖ : ℂ) := by
    calc
      _ = (∏ σ : L →ₐ[K] ℂ, f σ) * (∏ σ : L →ₐ[K] ℂ, (‖σ (α : L)‖ : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro σ _
        dsimp [f]
        rw [div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr (hnon σ))]
      _ = _ := by rw [hp, one_mul]
  have H := Algebra.norm_eq_prod_embeddings K ℂ (α : L)
  change v.embedding (Algebra.norm K (α : L)) = _ at H
  rw [hmul, ← InfinitePlace.embedding_of_isReal_apply hv] at H
  have He : v.embedding_of_isReal hv (Algebra.norm K (α : L)) =
      ∏ σ : L →ₐ[K] ℂ, ‖σ (α : L)‖ := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_prod] using H
  change 0 < v.embedding_of_isReal hv (Algebra.norm K (α : L))
  rw [He]
  exact Finset.prod_pos fun σ _ => norm_pos_iff.mpr (hnon σ)

theorem relNorm_mem_raySubgroup (𝔪 : Modulus K) {I : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    (hI : I ∈ (𝔪.induce L).raySubgroup) : relNorm K L I ∈ 𝔪.raySubgroup  := by
  obtain ⟨α,hα,rfl⟩ := hI
  refine ⟨Units.map (Algebra.norm K) α, ⟨normUnit_congruence_core 𝔪 hα.1,
    normUnit_realPos_core 𝔪 hα.2⟩, ?_⟩
  exact (relNorm_toPrincipalIdeal K L α).symm

theorem map_relNorm_raySubgroup_le (𝔪 : Modulus K) :
    (𝔪.induce L).raySubgroup.map (relNorm K L) ≤ 𝔪.raySubgroup  := by
  rintro _ ⟨I,hI,rfl⟩
  exact relNorm_mem_raySubgroup 𝔪 hI

end NumberField

end Modulus

end NumberField
