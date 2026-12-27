/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_70_Conorm
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import NumberFields_Keune_2023.Ch13.Proposition_13_19_ResidueReduction

/-! # Lemma 15.2 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain

namespace NumberField

universe u

variable {K L K' L' : Type u} [Field K] [Field L] [Field K'] [Field L']
  [NumberField K] [NumberField L] [NumberField K'] [NumberField L']
  [Algebra K L] [Algebra K' L']

noncomputable section

private theorem fractionRingEquiv_eq (e : K ≃+* K') :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') (RingOfIntegers.mapRingEquiv e) = e := by
  apply RingEquiv.toRingHom_injective
  apply IsLocalization.ringHom_ext (𝓞 K)⁰
  ext x
  change IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') (RingOfIntegers.mapRingEquiv e)
    (algebraMap (𝓞 K) K x) = e (algebraMap (𝓞 K) K x)
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

private theorem fractionalIdealTransport_coeIdeal (e : K ≃+* K') (I : Ideal (𝓞 K)) :
    FractionalIdeal.ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv e)
      (I : FractionalIdeal (𝓞 K)⁰ K) =
      (I.map (RingOfIntegers.mapRingEquiv e) : FractionalIdeal (𝓞 K')⁰ K') := by
  letI : RingHomInvPair
      (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 K')
      ((RingOfIntegers.mapRingEquiv e).symm : 𝓞 K' →+* 𝓞 K) :=
    RingHomInvPair.of_ringEquiv (RingOfIntegers.mapRingEquiv e)
  letI : RingHomInvPair
      ((RingOfIntegers.mapRingEquiv e).symm : 𝓞 K' →+* 𝓞 K)
      (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 K') :=
    RingHomInvPair.of_ringEquiv (RingOfIntegers.mapRingEquiv e).symm
  ext x
  rw [FractionalIdeal.ringEquivOfRingEquiv_apply]
  change x ∈ (I : FractionalIdeal (𝓞 K)⁰ K).val.map
      (IsFractionRing.semilinearEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv e)).toLinearMap ↔
    x ∈ (I.map (RingOfIntegers.mapRingEquiv e) : FractionalIdeal (𝓞 K')⁰ K')
  rw [Submodule.mem_map, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hy
    change IsFractionRing.semilinearEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv e)
      (algebraMap (𝓞 K) K a) = x at hxy
    rw [IsFractionRing.semilinearEquivOfRingEquiv_apply, fractionRingEquiv_eq] at hxy
    exact ⟨RingOfIntegers.mapRingEquiv e a, Ideal.mem_map_of_mem _ ha, hxy⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_of_equiv (RingOfIntegers.mapRingEquiv e) b).mp hb
    refine ⟨algebraMap (𝓞 K) K a, FractionalIdeal.mem_coeIdeal_of_mem _ ha, ?_⟩
    change IsFractionRing.semilinearEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv e)
      (algebraMap (𝓞 K) K a) = _
    rw [IsFractionRing.semilinearEquivOfRingEquiv_apply, fractionRingEquiv_eq]
    rfl

/-- Transport of fractional ideals along a field isomorphism. -/
noncomputable def fractionalIdealUnitTransport (e : K ≃+* K') :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (FractionalIdeal (𝓞 K')⁰ K')ˣ :=
  Units.map (FractionalIdeal.ringEquivOfRingEquiv K K'
    (NumberField.RingOfIntegers.mapRingEquiv e)).toMonoidHom

private theorem intNorm_transport (eK : K ≃+* K') (eL : L ≃+* L')
    (h : ∀ a : K, eL (algebraMap K L a) = algebraMap K' L' (eK a)) (x : 𝓞 L) :
    RingOfIntegers.mapRingEquiv eK (Algebra.intNorm (𝓞 K) (𝓞 L) x) =
      Algebra.intNorm (𝓞 K') (𝓞 L') (RingOfIntegers.mapRingEquiv eL x) := by
  apply RingOfIntegers.coe_injective
  change eK (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 L) x)) =
    algebraMap (𝓞 K') K' (Algebra.intNorm (𝓞 K') (𝓞 L') (RingOfIntegers.mapRingEquiv eL x))
  rw [Algebra.algebraMap_intNorm (L := L), Algebra.algebraMap_intNorm (L := L')]
  change eK (Algebra.norm K (x : L)) = Algebra.norm K' (eL (x : L))
  have hc : (algebraMap K' L').comp eK.toRingHom = eL.toRingHom.comp (algebraMap K L) :=
    RingHom.ext fun a => (h a).symm
  simpa using congrArg eK (Algebra.norm_eq_of_equiv_equiv eK eL hc (x : L))

private theorem idealNorm_transport (eK : K ≃+* K') (eL : L ≃+* L')
    (h : ∀ a : K, eL (algebraMap K L a) = algebraMap K' L' (eK a)) (I : Ideal (𝓞 L)) :
    Ideal.relNorm (𝓞 K') (I.map (RingOfIntegers.mapRingEquiv eL)) =
      (Ideal.relNorm (𝓞 K) I).map (RingOfIntegers.mapRingEquiv eK) := by
  rw [Ideal.relNorm_apply]
  change _ = Ideal.map (RingOfIntegers.mapRingEquiv eK).toRingHom (Ideal.relNorm (𝓞 K) I)
  rw [Ideal.map_relNorm]
  congr 1
  ext y
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_of_equiv (RingOfIntegers.mapRingEquiv eL) b).mp hb
    exact ⟨a,ha,intNorm_transport eK eL h a⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨RingOfIntegers.mapRingEquiv eL a, Ideal.mem_map_of_mem _ ha,
      (intNorm_transport eK eL h a).symm⟩

/-- The ideal norm square commutes for compatible field isomorphisms, in
particular for a complex embedding and its restriction to the base field. -/
theorem relNorm_comp_fractionalIdealUnitTransport (eK : K ≃+* K') (eL : L ≃+* L')
    (h : ∀ a : K, eL (algebraMap K L a) = algebraMap K' L' (eK a)) :
    (relNorm K' L').comp (fractionalIdealUnitTransport eL) =
      (fractionalIdealUnitTransport eK).comp (relNorm K L) := by
  apply MonoidHom.ext
  intro I
  change I ∈ ((relNorm K' L').comp (fractionalIdealUnitTransport eL)).eqLocus
    ((fractionalIdealUnitTransport eK).comp (relNorm K L))
  apply fractionalIdeal_mem_of_prime_factors
  intro q hq
  let Q := Units.mk0 (q.asIdeal : FractionalIdeal (𝓞 L)⁰ L) (by simpa using q.ne_bot)
  let J := q.asIdeal.map (RingOfIntegers.mapRingEquiv eL)
  have hJ : J ≠ ⊥ := fun h => q.ne_bot
    ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv eL).injective).mp h)
  have he : fractionalIdealUnitTransport eL Q =
      Units.mk0 (J : FractionalIdeal (𝓞 L')⁰ L') (by simpa using hJ) :=
    Units.ext (fractionalIdealTransport_coeIdeal eL q.asIdeal)
  change relNorm K' L' (fractionalIdealUnitTransport eL Q) =
    fractionalIdealUnitTransport eK (relNorm K L Q)
  rw [he]
  apply Units.ext
  change (relNorm K' L' (Units.mk0 (J : FractionalIdeal (𝓞 L')⁰ L') (by simpa using hJ))).val =
    FractionalIdeal.ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv eK) (relNorm K L Q).val
  rw [relNorm_coeIdeal K' L' J hJ, relNorm_coeIdeal K L q.asIdeal q.ne_bot,
    fractionalIdealTransport_coeIdeal, idealNorm_transport eK eL h]

/-- Pullback along the ideal transport commutes with conorm. The equation
holds for ideal characters and therefore for ray characters on their
coprime ideal groups after restriction. -/
theorem conorm_comp_fractionalIdealCharacterPullback (eK : K ≃+* K') (eL : L ≃+* L')
    (h : ∀ a : K, eL (algebraMap K L a) = algebraMap K' L' (eK a))
    (χ : (FractionalIdeal (𝓞 K')⁰ K')ˣ →* ℂˣ) :
    (χ.comp (fractionalIdealUnitTransport eK)).comp (relNorm K L) =
      (χ.comp (relNorm K' L')).comp (fractionalIdealUnitTransport eL) := by
  apply MonoidHom.ext
  intro I
  exact congrArg χ (DFunLike.congr_fun
    (relNorm_comp_fractionalIdealUnitTransport eK eL h).symm I)

private def sourcePrime (e : K ≃+* K') (q : HeightOneSpectrum (𝓞 K')) :
    HeightOneSpectrum (𝓞 K) := by
  let f := RingOfIntegers.mapRingEquiv e
  refine ⟨q.asIdeal.comap f, Ideal.comap_isPrime f q.asIdeal, ?_⟩
  intro h
  have he := Ideal.map_comap_eq_self_of_equiv f q.asIdeal
  rw [h, Ideal.map_bot] at he
  exact q.ne_bot he.symm

private theorem sourcePrime_map (e : K ≃+* K') (q : HeightOneSpectrum (𝓞 K')) :
    (sourcePrime e q).asIdeal.map (RingOfIntegers.mapRingEquiv e) = q.asIdeal :=
  Ideal.map_comap_eq_self_of_equiv _ _

private def countHom {F : Type u} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F)) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (FractionalIdeal.count F p I.val)
  map_one' := FractionalIdeal.count_one F p
  map_mul' I J := FractionalIdeal.count_mul F p I.ne_zero J.ne_zero

private theorem transportCount (e : K ≃+* K') (q : HeightOneSpectrum (𝓞 K'))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.count K' q (fractionalIdealUnitTransport e I).val =
      FractionalIdeal.count K (sourcePrime e q) I.val := by
  classical
  let p := sourcePrime e q
  change I ∈ ((countHom q).comp (fractionalIdealUnitTransport e)).eqLocus (countHom p)
  apply fractionalIdeal_mem_of_prime_factors
  intro v hv
  let f := RingOfIntegers.mapRingEquiv e
  let w : HeightOneSpectrum (𝓞 K') := ⟨v.asIdeal.map f, inferInstance,
    fun h => v.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)⟩
  change FractionalIdeal.count K' q
    (FractionalIdeal.ringEquivOfRingEquiv K K' f (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) =
      FractionalIdeal.count K p (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
  rw [fractionalIdealTransport_coeIdeal]
  change FractionalIdeal.count K' q (w.asIdeal : FractionalIdeal (𝓞 K')⁰ K') =
    FractionalIdeal.count K p (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
  by_cases he : v = p
  · have hw : w = q := by
      apply HeightOneSpectrum.ext
      change v.asIdeal.map f = q.asIdeal
      rw [he, sourcePrime_map]
    rw [he, hw, FractionalIdeal.count_self, FractionalIdeal.count_self]
  · have hw : w ≠ q := by
      intro hw
      apply he
      apply HeightOneSpectrum.ext
      change v.asIdeal = q.asIdeal.comap f
      have hh : v.asIdeal.map f = q.asIdeal := congrArg HeightOneSpectrum.asIdeal hw
      ext x
      change x ∈ v.asIdeal ↔ f x ∈ q.asIdeal
      rw [← hh]
      exact (Ideal.apply_mem_of_equiv_iff (f := f)).symm
    rw [FractionalIdeal.count_maximal_coprime K' q hw,
      FractionalIdeal.count_maximal_coprime K p he]

private theorem transportPrincipal (e : K ≃+* K') (x : Kˣ) :
    fractionalIdealUnitTransport e (toPrincipalIdeal (𝓞 K) K x) =
      toPrincipalIdeal (𝓞 K') K' (Units.map e.toMonoidHom x) := by
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv e)
    (toPrincipalIdeal (𝓞 K) K x).val = _
  rw [coe_toPrincipalIdeal, FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,
    fractionRingEquiv_eq, coe_toPrincipalIdeal]
  rfl

private theorem transportValuation (e : K ≃+* K') (q : HeightOneSpectrum (𝓞 K')) (x : K) :
    q.valuation K' (e x) = (sourcePrime e q).valuation K x := by
  by_cases h : x = 0
  · simp [h]
  let α := Units.mk0 x h
  change q.valuation K' (↑(Units.map e.toMonoidHom α) : K') =
    (sourcePrime e q).valuation K (α : K)
  rw [Modulus.valuation_toPrincipalIdeal, Modulus.valuation_toPrincipalIdeal,
    ← transportPrincipal, transportCount]

private theorem transportFiniteExponent (e : K ≃+* K') (m : Modulus K) (m' : Modulus K')
    (hm : m'.finitePart = m.finitePart.map (RingOfIntegers.mapRingEquiv e))
    (q : HeightOneSpectrum (𝓞 K')) :
    m'.finiteExponent q = m.finiteExponent (sourcePrime e q) := by
  classical
  let I := Units.mk0 (m.finitePart : FractionalIdeal (𝓞 K)⁰ K) (by simpa using m.finitePart_ne_bot)
  have h := transportCount e q I
  change FractionalIdeal.count K' q
    (FractionalIdeal.ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv e)
      (m.finitePart : FractionalIdeal (𝓞 K)⁰ K)) =
    FractionalIdeal.count K (sourcePrime e q) (m.finitePart : FractionalIdeal (𝓞 K)⁰ K) at h
  rw [fractionalIdealTransport_coeIdeal, ← hm, FractionalIdeal.count_coe K' q m'.finitePart_ne_bot,
    FractionalIdeal.count_coe K (sourcePrime e q) m.finitePart_ne_bot] at h
  exact_mod_cast h

private theorem transport_mem_coprime (e : K ≃+* K') (m : Modulus K) (m' : Modulus K')
    (hm : m'.finitePart = m.finitePart.map (RingOfIntegers.mapRingEquiv e))
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hI : I ∈ m.coprimeSubgroup) :
    fractionalIdealUnitTransport e I ∈ m'.coprimeSubgroup := by
  intro q hq
  rw [transportCount]
  apply hI
  rwa [← transportFiniteExponent e m m' hm q]

private theorem transport_mem_ray (e : K ≃+* K') (m : Modulus K) (m' : Modulus K')
    (hfin : m'.finitePart = m.finitePart.map (RingOfIntegers.mapRingEquiv e))
    (hinf : ∀ w : InfinitePlace K', w ∈ m'.infinitePart ↔
      w.comap (e : K →+* K') ∈ m.infinitePart)
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hI : I ∈ m.raySubgroup) :
    fractionalIdealUnitTransport e I ∈ m'.raySubgroup := by
  obtain ⟨α,hα,rfl⟩ := hI
  refine ⟨Units.map e.toMonoidHom α, ?_, (transportPrincipal e α).symm⟩
  constructor
  · intro q hq
    change q.valuation K' (e (α : K) - 1) ≤ _
    rw [← map_one e, ← map_sub, transportValuation, transportFiniteExponent e m m' hfin q]
    exact hα.1 _ (by rwa [← transportFiniteExponent e m m' hfin q])
  · intro w hw hwr
    have hr := hwr.comap (e : K →+* K')
    have hp := hα.2 (w.comap e.toRingHom) ((hinf w).mp hw) hr
    have he : (w.comap e.toRingHom).embedding_of_isReal hr (α : K) =
        w.embedding_of_isReal hwr (e (α : K)) := by
      apply Complex.ofReal_injective
      rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply,
        InfinitePlace.comap_embedding_of_isReal e.toRingHom hr]
      rfl
    rwa [he] at hp

private theorem transportInverse (e : K ≃+* K') (I : (FractionalIdeal (𝓞 K')⁰ K')ˣ) :
    fractionalIdealUnitTransport e (fractionalIdealUnitTransport e.symm I) = I := by
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv e)
    (FractionalIdeal.ringEquivOfRingEquiv K' K (RingOfIntegers.mapRingEquiv e.symm) I.val) = I.val
  have h : RingOfIntegers.mapRingEquiv e.symm = (RingOfIntegers.mapRingEquiv e).symm := by
    ext x
    rfl
  rw [h, ← FractionalIdeal.ringEquivOfRingEquiv_symm_eq, RingEquiv.apply_symm_apply]

private theorem inverseModulusTransport (e : K ≃+* K') (m : Modulus K) (m' : Modulus K')
    (hfin : m'.finitePart = m.finitePart.map (RingOfIntegers.mapRingEquiv e))
    (hinf : ∀ w : InfinitePlace K', w ∈ m'.infinitePart ↔
      w.comap (e : K →+* K') ∈ m.infinitePart) :
    m.finitePart = m'.finitePart.map (RingOfIntegers.mapRingEquiv e.symm) ∧
      ∀ w : InfinitePlace K, w ∈ m.infinitePart ↔
        w.comap (e.symm : K' →+* K) ∈ m'.infinitePart := by
  constructor
  · have h : RingOfIntegers.mapRingEquiv e.symm = (RingOfIntegers.mapRingEquiv e).symm := by
      ext x
      rfl
    rw [hfin, h, Ideal.map_symm]
    ext x
    change x ∈ m.finitePart ↔ RingOfIntegers.mapRingEquiv e x ∈ m.finitePart.map (RingOfIntegers.mapRingEquiv e)
    exact (Ideal.apply_mem_of_equiv_iff (f := RingOfIntegers.mapRingEquiv e)).symm
  · intro w
    rw [hinf]
    have he : (w.comap e.symm.toRingHom).comap e.toRingHom = w := by
      ext x
      change w (e.symm (e x)) = w x
      rw [e.symm_apply_apply]
    change w ∈ m.infinitePart ↔ (w.comap e.symm.toRingHom).comap e.toRingHom ∈ m.infinitePart
    rw [he]

private theorem transportCoprimeEquiv (e : K ≃+* K') (m : Modulus K) (m' : Modulus K')
    (hfin : m'.finitePart = m.finitePart.map (RingOfIntegers.mapRingEquiv e))
    (hinf : ∀ w : InfinitePlace K', w ∈ m'.infinitePart ↔
      w.comap (e : K →+* K') ∈ m.infinitePart) :
    ∃ E : m.coprimeSubgroup ≃* m'.coprimeSubgroup,
      (∀ I, (E I).val = fractionalIdealUnitTransport e I.val) ∧
      (m.raySubgroup.subgroupOf m.coprimeSubgroup).map E.toMonoidHom =
        m'.raySubgroup.subgroupOf m'.coprimeSubgroup := by
  obtain ⟨hf',hi'⟩ := inverseModulusTransport e m m' hfin hinf
  let E₀ : m.coprimeSubgroup →* m'.coprimeSubgroup :=
    ((fractionalIdealUnitTransport e).comp m.coprimeSubgroup.subtype).codRestrict _
      fun I => transport_mem_coprime e m m' hfin I.property
  have hE : Function.Bijective E₀ := by
    constructor
    · intro a b h
      apply Subtype.ext
      have he : fractionalIdealUnitTransport e a.val = fractionalIdealUnitTransport e b.val :=
        congrArg Subtype.val h
      have h' := congrArg (fractionalIdealUnitTransport e.symm) he
      have hA := transportInverse e.symm a.val
      have hB := transportInverse e.symm b.val
      rw [RingEquiv.symm_symm] at hA hB
      exact hA.symm.trans (h'.trans hB)
    · intro b
      refine ⟨⟨fractionalIdealUnitTransport e.symm b.val,
        transport_mem_coprime e.symm m' m hf' b.property⟩, ?_⟩
      apply Subtype.ext
      exact transportInverse e b.val
  let E := MulEquiv.ofBijective E₀ hE
  refine ⟨E, fun _ => rfl, ?_⟩
  apply le_antisymm
  · rintro _ ⟨I,hI,rfl⟩
    exact transport_mem_ray e m m' hfin hinf hI
  · intro J hJ
    have h := transport_mem_ray e.symm m' m hf' hi' (show J.val ∈ m'.raySubgroup from hJ)
    let I : m.coprimeSubgroup := ⟨fractionalIdealUnitTransport e.symm J.val,
      transport_mem_coprime e.symm m' m hf' J.property⟩
    exact ⟨I,h,Subtype.ext (transportInverse e J.val)⟩

private theorem transportInducedModulus (eK : K ≃+* K') (eL : L ≃+* L')
    (h : ∀ a : K, eL (algebraMap K L a) = algebraMap K' L' (eK a))
    (m : Modulus K) (m' : Modulus K')
    (hfin : m'.finitePart = m.finitePart.map (RingOfIntegers.mapRingEquiv eK))
    (hinf : ∀ w : InfinitePlace K', w ∈ m'.infinitePart ↔
      w.comap (eK : K →+* K') ∈ m.infinitePart) :
    (m'.induce L').finitePart = (m.induce L).finitePart.map (RingOfIntegers.mapRingEquiv eL) ∧
      ∀ w : InfinitePlace L', w ∈ (m'.induce L').infinitePart ↔
        w.comap (eL : L →+* L') ∈ (m.induce L).infinitePart := by
  have hcomp : (algebraMap (𝓞 K') (𝓞 L')).comp (RingOfIntegers.mapRingEquiv eK).toRingHom =
      (RingOfIntegers.mapRingEquiv eL).toRingHom.comp (algebraMap (𝓞 K) (𝓞 L)) := by
    apply RingHom.ext
    intro x
    apply RingOfIntegers.coe_injective
    exact (h (x : K)).symm
  constructor
  · rw [Modulus.induce_finitePart, Modulus.induce_finitePart, hfin]
    change Ideal.map (algebraMap (𝓞 K') (𝓞 L'))
      (Ideal.map (RingOfIntegers.mapRingEquiv eK).toRingHom m.finitePart) =
      Ideal.map (RingOfIntegers.mapRingEquiv eL).toRingHom
        (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) m.finitePart)
    rw [Ideal.map_map, Ideal.map_map, hcomp]
  · intro w
    have he : ((w.comap eL.toRingHom).comap (algebraMap K L)) =
        (w.comap (algebraMap K' L')).comap eK.toRingHom := by
      ext x
      change w (eL (algebraMap K L x)) = w (algebraMap K' L' (eK x))
      rw [h]
    rw [Modulus.mem_induce_infinitePart, Modulus.mem_induce_infinitePart]
    constructor
    · rintro ⟨v,hv,hw⟩
      haveI : w.1.LiesOver v.1 := hw
      have hvEq := InfinitePlace.LiesOver.comap_eq w v
      let v₀ := v.comap eK.toRingHom
      have heq : (w.comap eL.toRingHom).comap (algebraMap K L) = v₀ := by rw [he, hvEq]
      refine ⟨v₀, (hinf v).mp hv, ?_⟩
      constructor
      exact congrArg Subtype.val heq
    · rintro ⟨v,hv,hw⟩
      let v' := w.comap (algebraMap K' L')
      haveI : (w.comap eL.toRingHom).1.LiesOver v.1 := hw
      have hEq := InfinitePlace.LiesOver.comap_eq (w.comap eL.toRingHom) v
      have hv' : v'.comap eK.toRingHom ∈ m.infinitePart := by
        change (w.comap (algebraMap K' L')).comap eK.toRingHom ∈ m.infinitePart
        rwa [← he, hEq]
      refine ⟨v', (hinf v').mpr hv', ?_⟩
      constructor
      rfl

/-- At each transported modulus, the induced ray class transports make the
conorm square commute for Dirichlet characters. The ideal representative
conditions pin the two ray class equivalences. -/
theorem exists_rayCharacter_conorm_transport (eK : K ≃+* K') (eL : L ≃+* L')
    (h : ∀ a : K, eL (algebraMap K L a) = algebraMap K' L' (eK a))
    (m : Modulus K) (m' : Modulus K')
    (hfin : m'.finitePart = m.finitePart.map (NumberField.RingOfIntegers.mapRingEquiv eK))
    (hinf : ∀ w : InfinitePlace K', w ∈ m'.infinitePart ↔
      w.comap (eK : K →+* K') ∈ m.infinitePart) :
    ∃ (rK : m.RayClassGroup ≃* m'.RayClassGroup)
      (rL : (m.induce L).RayClassGroup ≃* (m'.induce L').RayClassGroup),
      (∀ I : m.coprimeSubgroup, ∃ J : m'.coprimeSubgroup,
        J.val = fractionalIdealUnitTransport eK I.val ∧
          rK (Modulus.RayClassGroup.mk m I) = Modulus.RayClassGroup.mk m' J) ∧
      (∀ I : (m.induce L).coprimeSubgroup, ∃ J : (m'.induce L').coprimeSubgroup,
        J.val = fractionalIdealUnitTransport eL I.val ∧
          rL (Modulus.RayClassGroup.mk (m.induce L) I) =
            Modulus.RayClassGroup.mk (m'.induce L') J) ∧
      ∀ χ : Modulus.DirichletChar K' m',
        Modulus.DirichletChar.conorm m L (χ.comp rK.toMonoidHom) =
          (Modulus.DirichletChar.conorm m' L' χ).comp rL.toMonoidHom := by
  obtain ⟨EK,hEK,hRayK⟩ := transportCoprimeEquiv eK m m' hfin hinf
  obtain ⟨hfL,hiL⟩ := transportInducedModulus eK eL h m m' hfin hinf
  obtain ⟨EL,hEL,hRayL⟩ := transportCoprimeEquiv eL (m.induce L) (m'.induce L') hfL hiL
  let rK := QuotientGroup.congr (m.raySubgroup.subgroupOf m.coprimeSubgroup)
    (m'.raySubgroup.subgroupOf m'.coprimeSubgroup) EK hRayK
  let rL := QuotientGroup.congr ((m.induce L).raySubgroup.subgroupOf (m.induce L).coprimeSubgroup)
    ((m'.induce L').raySubgroup.subgroupOf (m'.induce L').coprimeSubgroup) EL hRayL
  refine ⟨rK,rL,fun I => ⟨EK I,hEK I,rfl⟩,fun I => ⟨EL I,hEL I,rfl⟩,?_⟩
  intro χ
  apply MonoidHom.ext
  intro x
  obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective x
  have hN : EK (m.normHom L I) = m'.normHom L' (EL I) := by
    apply Subtype.ext
    rw [hEK, show (m'.normHom L' (EL I)).val = relNorm K' L' (EL I).val from rfl, hEL]
    exact (DFunLike.congr_fun (relNorm_comp_fractionalIdealUnitTransport eK eL h) I.val).symm
  change χ (Modulus.RayClassGroup.mk m' (EK (m.normHom L I))) =
    χ (Modulus.RayClassGroup.mk m' (m'.normHom L' (EL I)))
  rw [hN]

end

end NumberField
