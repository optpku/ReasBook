/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_Ideal

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFTransport
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F]

section
variable {F L F' L' : Type u} [Field F] [Field L] [Field F'] [Field L']
  [NumberField F] [NumberField L] [NumberField F'] [NumberField L']
  [Algebra F L] [Algebra F' L']

lemma int_ring_comp (eF : F ≃+* F') (eL : L ≃+* L')
    (h : (algebraMap F' L').comp eF.toRingHom =
      eL.toRingHom.comp (algebraMap F L)) :
    (algebraMap (𝓞 F') (𝓞 L')).comp (RingOfIntegers.mapRingEquiv eF).toRingHom =
      (RingOfIntegers.mapRingEquiv eL).toRingHom.comp (algebraMap (𝓞 F) (𝓞 L)) := by
  apply RingHom.ext
  intro x
  apply RingOfIntegers.coe_injective
  change algebraMap F' L' (eF (x : F)) = eL (algebraMap F L (x : F))
  exact DFunLike.congr_fun h x.val

set_option maxHeartbeats 2000000 in
lemma unram (eF : F ≃+* F') (eL : L ≃+* L')
    (h : (algebraMap F' L').comp eF.toRingHom =
      eL.toRingHom.comp (algebraMap F L))
    (p : HeightOneSpectrum (𝓞 F'))
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) (p.asIdeal.comap (RingOfIntegers.mapRingEquiv eF))) :
    Algebra.IsUnramifiedIn (𝓞 L') p.asIdeal := by
  classical
  letI : Module.Finite (𝓞 F) (𝓞 L) := IsIntegralClosure.finite (𝓞 F) F L (𝓞 L)
  letI : Module.Finite (𝓞 F') (𝓞 L') := IsIntegralClosure.finite (𝓞 F') F' L' (𝓞 L')
  letI : Algebra.IsIntegral (𝓞 F) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  letI : Algebra.IsIntegral (𝓞 F') (𝓞 L') := IsIntegralClosure.isIntegral_algebra _ L'
  letI : FaithfulSMul (𝓞 F) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ F L
  letI : FaithfulSMul (𝓞 F') (𝓞 L') := FaithfulSMul.of_field_isFractionRing _ _ F' L'
  let f := RingOfIntegers.mapRingEquiv eF
  let g := RingOfIntegers.mapRingEquiv eL
  have hc := int_ring_comp eF eL h
  let p₀ : HeightOneSpectrum (𝓞 F) :=
    ⟨p.asIdeal.comap f, Ideal.comap_isPrime f p.asIdeal, by
      intro he
      have hmap := Ideal.map_comap_eq_self_of_equiv f p.asIdeal
      rw [he, Ideal.map_bot] at hmap
      exact p.ne_bot hmap.symm⟩
  have hpmap : p₀.asIdeal.map f = p.asIdeal := Ideal.map_comap_eq_self_of_equiv _ _
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro Q hQ hQP
  letI := hQ
  letI := hQP
  let Q₀ := Q.comap g
  letI : Q₀.IsPrime := Ideal.comap_isPrime g Q
  have hQmap : Q₀.map g = Q := Ideal.map_comap_eq_self_of_equiv _ _
  letI : Q₀.LiesOver p₀.asIdeal := ⟨by
    change p.asIdeal.comap f.toRingHom = (Q.comap g.toRingHom).comap (algebraMap (𝓞 F) (𝓞 L))
    have hpQ : p.asIdeal = Q.comap (algebraMap (𝓞 F') (𝓞 L')) := Q.over_def p.asIdeal
    rw [hpQ, Ideal.comap_comap, Ideal.comap_comap]
    exact congrArg (Q.comap ·) hc⟩
  have hmap : (p₀.asIdeal.map (algebraMap (𝓞 F) (𝓞 L))).map g =
      p.asIdeal.map (algebraMap (𝓞 F') (𝓞 L')) := by
    change (p₀.asIdeal.map (algebraMap (𝓞 F) (𝓞 L))).map g.toRingHom =
      p.asIdeal.map (algebraMap (𝓞 F') (𝓞 L'))
    rw [Ideal.map_map, ← hc, ← Ideal.map_map]
    exact congrArg (Ideal.map (algebraMap (𝓞 F') (𝓞 L'))) hpmap
  have hram : p₀.asIdeal.ramificationIdx' Q₀ = p.asIdeal.ramificationIdx' Q := by
    unfold Ideal.ramificationIdx'
    congr 1
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hle
      rw [← hmap, ← hQmap, ← Ideal.map_pow]
      exact Ideal.map_mono hle
    · intro hle
      rw [← hmap, ← hQmap, ← Ideal.map_pow] at hle
      have hle' := Ideal.map_le_iff_le_comap.mp hle
      rw [Ideal.comap_map_of_bijective _ g.bijective] at hle'
      exact hle'
  have hp₀ : p₀.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.mpr p₀.ne_bot
  have hp' : p.asIdeal.map (algebraMap (𝓞 F') (𝓞 L')) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.mpr p.ne_bot
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx' p.asIdeal Q hp', ← hram,
    Ideal.ramificationIdx'_eq_ramificationIdx' p₀.asIdeal Q₀ hp₀]
  exact hunr.ramificationIdx_eq_one (show Q₀.LiesOver p₀.asIdeal from inferInstance)

end
variable {L M : Type u} [Field L] [Field M] [NumberField L] [NumberField M]
  [Algebra K L] [Algebra F M]

set_option maxHeartbeats 2000000 in
def conjugate (e : K ≃+* F) (σ : L ≃+* M)
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap F M (e x)) :
    Gal(L/K) ≃* Gal(M/F) where
  toFun τ := {
    (σ.symm.trans τ.toRingEquiv).trans σ with
    commutes' := by
      intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      change σ (τ (σ.symm (algebraMap F M (e x)))) = _
      rw [← hs,σ.symm_apply_apply,τ.commutes] }
  invFun τ := {
    (σ.trans τ.toRingEquiv).trans σ.symm with
    commutes' := by
      intro x
      change σ.symm (τ (σ (algebraMap K L x))) = _
      rw [hs,τ.commutes,← hs,σ.symm_apply_apply] }
  left_inv τ := by
    ext x
    change σ.symm (σ (τ (σ.symm (σ x)))) = τ x
    simp
  right_inv τ := by
    ext x
    change σ (σ.symm (τ (σ (σ.symm x)))) = τ x
    simp
  map_mul' τ ρ := by
    ext x
    change σ (τ (ρ (σ.symm x))) = σ (τ (σ.symm (σ (ρ (σ.symm x)))))
    rw [σ.symm_apply_apply]

set_option maxHeartbeats 2000000 in
lemma unram_prime [FiniteDimensional K L] [FiniteDimensional F M]
    (e : K ≃+* F) (σ : L ≃+* M)
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap F M (e x))
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 M) (primes e p).asIdeal := by
  apply unram e σ (RingHom.ext fun z => (hs z).symm)
  rw [prime_val]
  have he := p.asIdeal.comap_map_of_bijective (RingOfIntegers.mapRingEquiv e)
    (RingOfIntegers.mapRingEquiv e).bijective
  exact he.symm ▸ hp
end NumberField.NFTransport
