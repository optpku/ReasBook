/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_118_HilbertClassField
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Proposition 15.69 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField IsMulCommutative
open NumberField.InfinitePlace
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

section Transport

variable {F L F' L' : Type u} [Field F] [Field L] [Field F'] [Field L']
  [NumberField F] [NumberField L] [NumberField F'] [NumberField L']
  [Algebra F L] [Algebra F' L']

private theorem int_ring_comp (eF : F ≃+* F') (eL : L ≃+* L')
    (h : (algebraMap F' L').comp eF.toRingHom =
      eL.toRingHom.comp (algebraMap F L)) :
    (algebraMap (𝓞 F') (𝓞 L')).comp (RingOfIntegers.mapRingEquiv eF).toRingHom =
      (RingOfIntegers.mapRingEquiv eL).toRingHom.comp (algebraMap (𝓞 F) (𝓞 L)) := by
  apply RingHom.ext
  intro x
  apply RingOfIntegers.coe_injective
  change algebraMap F' L' (eF (x : F)) = eL (algebraMap F L (x : F))
  exact DFunLike.congr_fun h x.val

private theorem allFiniteUnramified_transport (eF : F ≃+* F') (eL : L ≃+* L')
    (h : (algebraMap F' L').comp eF.toRingHom =
      eL.toRingHom.comp (algebraMap F L))
    (hunr : ∀ p : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    ∀ p : HeightOneSpectrum (𝓞 F'), Algebra.IsUnramifiedIn (𝓞 L') p.asIdeal := by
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
  intro p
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
  exact (hunr p₀).ramificationIdx_eq_one inferInstance

private theorem mult_comap_equiv (e : F ≃+* F') (w : InfinitePlace F') :
    mult (w.comap e.toRingHom) = mult w := by
  have he := isReal_comap_iff e (w := w)
  unfold mult
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (he.mp h₁)).elim
  · exact (h₁ (he.mpr h₂)).elim
  · rfl

private theorem infiniteUnramified_transport (eF : F ≃+* F') (eL : L ≃+* L')
    (h : (algebraMap F' L').comp eF.toRingHom =
      eL.toRingHom.comp (algebraMap F L))
    (hunr : IsUnramifiedAtInfinitePlaces F L) :
    IsUnramifiedAtInfinitePlaces F' L' := by
  refine ⟨?_⟩
  intro w
  have h' := hunr.isUnramified (w.comap eL.toRingHom)
  unfold NumberField.InfinitePlace.IsUnramified at h' ⊢
  rw [← InfinitePlace.comap_comp, ← h, InfinitePlace.comap_comp,
    mult_comap_equiv, mult_comap_equiv] at h'
  exact h'

private theorem abelian_transport (eF : F ≃+* F') (eL : L ≃+* L')
    (h : (algebraMap F' L').comp eF.toRingHom =
      eL.toRingHom.comp (algebraMap F L)) [IsAbelianGalois F L] :
    IsAbelianGalois F' L' := by
  letI : IsGalois F' L' := IsGalois.of_equiv_equiv h
  let lift (σ : L' ≃ₐ[F'] L') : L ≃ₐ[F] L :=
    { __ := eL.trans (σ.toRingEquiv.trans eL.symm)
      commutes' x := by
        change eL.symm (σ (eL (algebraMap F L x))) = algebraMap F L x
        rw [← show algebraMap F' L' (eF x) = eL (algebraMap F L x) from DFunLike.congr_fun h x,
          σ.commutes]
        rw [show algebraMap F' L' (eF x) = eL (algebraMap F L x) from DFunLike.congr_fun h x,
          eL.symm_apply_apply] }
  have lift_apply (σ : L' ≃ₐ[F'] L') (x : L) : lift σ x = eL.symm (σ (eL x)) := rfl
  refine { is_comm.comm := ?_ }
  intro σ τ
  apply AlgEquiv.ext
  intro x
  have hc := congrArg (fun f : L ≃ₐ[F] L => eL (f (eL.symm x))) (mul_comm (lift σ) (lift τ))
  simpa only [AlgEquiv.mul_apply, lift_apply, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] using hc

end Transport

section HilbertTower

variable {F K L : Type u} [Field F] [Field K] [Field L]
  [NumberField F] [NumberField K] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
  [IsGalois F K]

private theorem extend_hilbertAut (hh : IsHilbertClassField K L) (τ : K ≃ₐ[F] K) :
    ∃ σ : L ≃ₐ[F] L, ∀ x : K, σ (algebraMap K L x) = algebraMap K L (τ x) := by
  classical
  let T := ULift.{0} L
  letI : Field T := inferInstanceAs (Field (ULift.{0} L))
  let e : L ≃+* T := ULift.ringEquiv.symm
  letI : NumberField T := NumberField.of_ringEquiv L T e
  letI : Algebra K T := ((e.toRingHom.comp (algebraMap K L)).comp τ.symm.toRingHom).toAlgebra
  letI : Module K T := (inferInstance : Algebra K T).toModule
  have hcomp : (algebraMap K T).comp τ.toRingEquiv.toRingHom = e.toRingHom.comp (algebraMap K L) := by
    apply RingHom.ext
    intro x
    change e (algebraMap K L (τ.symm (τ x))) = e (algebraMap K L x)
    rw [AlgEquiv.symm_apply_apply]
  letI : IsAbelianGalois K L := hh.1
  letI : IsAbelianGalois K T := abelian_transport τ.toRingEquiv e hcomp
  have hf := allFiniteUnramified_transport τ.toRingEquiv e hcomp hh.2.1
  have hi := infiniteUnramified_transport τ.toRingEquiv e hcomp hh.2.2.1
  obtain ⟨f,hf'⟩ := hh.2.2.2 T inferInstance hf hi
  have hdim : Module.finrank K T = Module.finrank K L :=
    (Algebra.finrank_eq_of_equiv_equiv τ.toRingEquiv e hcomp).symm
  have hsurj : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := f.toLinearMap)).mp hf'
  let g := AlgEquiv.ofBijective f ⟨hf',hsurj⟩
  let r : L ≃+* L := e.trans g.toRingEquiv
  have hr (x : K) : r (algebraMap K L x) = algebraMap K L (τ x) := by
    change g (e (algebraMap K L x)) = _
    rw [← show algebraMap K T (τ x) = e (algebraMap K L x) from DFunLike.congr_fun hcomp x,
      AlgEquiv.commutes]
  let σ : L ≃ₐ[F] L :=
    { __ := r
      commutes' x := by
        change r (algebraMap F L x) = algebraMap F L x
        rw [IsScalarTower.algebraMap_apply F K L, hr, AlgEquiv.commutes] }
  exact ⟨σ, hr⟩

/-- A Hilbert class field of a number field Galois over the base is itself Galois over the base. -/
theorem isGalois_hilbertClassField_tower (hh : IsHilbertClassField K L) :
    IsGalois F L := by
  classical
  letI : IsAbelianGalois K L := hh.1
  choose s hs using (fun τ : K ≃ₐ[F] K => extend_hilbertAut hh τ)
  let j : (K ≃ₐ[F] K) × (L ≃ₐ[K] L) → (L ≃ₐ[F] L) :=
    fun a => s a.1 * a.2.restrictScalars F
  have hj : Function.Injective j := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have ha : a = a' := by
      apply AlgEquiv.ext
      intro x
      have he := DFunLike.congr_fun h (algebraMap K L x)
      change s a (b (algebraMap K L x)) = s a' (b' (algebraMap K L x)) at he
      rw [b.commutes,b'.commutes,hs,hs] at he
      exact (algebraMap K L).injective he
    subst a'
    have he : b.restrictScalars F = b'.restrictScalars F := mul_left_cancel h
    exact Prod.ext rfl (AlgEquiv.restrictScalars_injective F he)
  have hc := Nat.card_le_card_of_injective j hj
  rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    Module.finrank_mul_finrank] at hc
  have hle := Nat.card_le_card_of_injective (fun x : L ≃ₐ[F] L => x.toAlgHom) (fun a b h => AlgEquiv.ext (fun x => DFunLike.congr_fun h x))
  exact IsGalois.of_card_aut_eq_finrank F L (le_antisymm
    (hle.trans (card_algHom_le_finrank F L L)) hc)

end HilbertTower

variable {K K₁ K₂ : Type u} [Field K] [NumberField K] [Field K₁] [NumberField K₁] [Field K₂]
  [NumberField K₂] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K K₂] [IsScalarTower K K₁ K₂]
  [FiniteDimensional K K₂]

private theorem unramified_intermediateField (E : IntermediateField K K₂)
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 K₂) p.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal := by
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : Module.Finite (𝓞 K) (𝓞 K₂) := IsIntegralClosure.finite (𝓞 K) K K₂ (𝓞 K₂)
  letI : Module.Finite (𝓞 E) (𝓞 K₂) := IsIntegralClosure.finite (𝓞 E) E K₂ (𝓞 K₂)
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro r hr hlo
  letI : r.IsPrime := hr
  letI : r.LiesOver p.asIdeal := hlo
  obtain ⟨⟨q,hq,hqr⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 K₂) r
  letI : q.IsPrime := hq
  letI : q.LiesOver r := hqr
  letI : q.LiesOver p.asIdeal := Ideal.LiesOver.trans q r p.asIdeal
  have he := hp.ramificationIdx_eq_one (𝔓 := q) inferInstance
  exact Nat.dvd_one.mp (he ▸ Ideal.ramificationIdx_below_dvd (R := 𝓞 K) r q)

private theorem unramified_tower
    (h₁ : ∀ p : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 K₁) p.asIdeal)
    (h₂ : ∀ p : HeightOneSpectrum (𝓞 K₁), Algebra.IsUnramifiedIn (𝓞 K₂) p.asIdeal) :
    ∀ p : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 K₂) p.asIdeal := by
  letI : Module.Finite (𝓞 K) (𝓞 K₁) := IsIntegralClosure.finite (𝓞 K) K K₁ (𝓞 K₁)
  letI : Module.Finite (𝓞 K₁) (𝓞 K₂) := IsIntegralClosure.finite (𝓞 K₁) K₁ K₂ (𝓞 K₂)
  letI : Module.Finite (𝓞 K) (𝓞 K₂) := IsIntegralClosure.finite (𝓞 K) K K₂ (𝓞 K₂)
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 K₁) := IsIntegralClosure.isIntegral_algebra _ K₁
  letI : Algebra.IsIntegral (𝓞 K₁) (𝓞 K₂) := IsIntegralClosure.isIntegral_algebra _ K₂
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 K₂) := IsIntegralClosure.isIntegral_algebra _ K₂
  letI : FaithfulSMul (𝓞 K) (𝓞 K₁) := FaithfulSMul.of_field_isFractionRing _ _ K K₁
  letI : FaithfulSMul (𝓞 K₁) (𝓞 K₂) := FaithfulSMul.of_field_isFractionRing _ _ K₁ K₂
  letI : FaithfulSMul (𝓞 K) (𝓞 K₂) := FaithfulSMul.of_field_isFractionRing _ _ K K₂
  letI : Module.Flat (𝓞 K₁) (𝓞 K₂) := inferInstance
  intro p
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro q hq hqp
  letI := hq
  letI := hqp
  let r := q.under (𝓞 K₁)
  letI : q.LiesOver r := inferInstance
  letI : r.IsPrime := Ideal.comap_isPrime _ q
  letI : r.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot q r p.asIdeal
  let r₀ : HeightOneSpectrum (𝓞 K₁) :=
    ⟨r, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot r⟩
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) r q,
    (h₁ p).ramificationIdx_eq_one (show r.LiesOver p.asIdeal from inferInstance),
    (h₂ r₀).ramificationIdx_eq_one (show q.LiesOver r₀.asIdeal from inferInstance), one_mul]

theorem isGalois_of_isHilbertClassField (h₁ : IsHilbertClassField K K₁)
    (h₂ : IsHilbertClassField K₁ K₂) : IsGalois K K₂ := by
  letI : IsAbelianGalois K K₁ := h₁.1
  exact isGalois_hilbertClassField_tower h₂

theorem fixedField_commutator_eq_of_isHilbertClassField (h₁ : IsHilbertClassField K K₁)
    (h₂ : IsHilbertClassField K₁ K₂) :
    IntermediateField.fixedField (commutator Gal(K₂/K)) =
      (⊥ : IntermediateField K₁ K₂).restrictScalars K := by
  classical
  letI : IsAbelianGalois K K₁ := h₁.1
  letI : IsAbelianGalois K₁ K₂ := h₂.1
  letI : IsGalois K K₂ := isGalois_of_isHilbertClassField h₁ h₂
  let G := Gal(K₂/K)
  let E := IntermediateField.fixedField (commutator G)
  let B := (⊥ : IntermediateField K₁ K₂).restrictScalars K
  letI : IsAbelianGalois K E := by
    letI : IsGalois K E := inferInstance
    let e : Abelianization G ≃* Gal(E/K) := IsGalois.normalAutEquivQuotient (commutator G)
    refine { is_comm.comm := ?_ }
    intro a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul, mul_comm]
  have hU := unramified_tower h₁.2.1 h₂.2.1
  letI : IsUnramifiedAtInfinitePlaces K K₁ := h₁.2.2.1
  letI : IsUnramifiedAtInfinitePlaces K₁ K₂ := h₂.2.2.1
  letI : IsUnramifiedAtInfinitePlaces K K₂ := IsUnramifiedAtInfinitePlaces.trans K K₁ K₂
  letI : IsUnramifiedAtInfinitePlaces K E := IsUnramifiedAtInfinitePlaces.bot K E K₂
  have hUE (p : HeightOneSpectrum (𝓞 K)) := unramified_intermediateField E p (hU p)
  obtain ⟨f,hf⟩ := h₁.2.2.2 E inferInstance hUE inferInstance
  let g : E →ₐ[K] K₂ := (IsScalarTower.toAlgHom K K₁ K₂).comp f
  have hEg : g.fieldRange = E := (IntermediateField.normal_iff_forall_fieldRange_eq.mp
    (inferInstance : Normal K E)) g
  have hEB : E ≤ B := by
    intro x hx
    rw [← hEg] at hx
    obtain ⟨y,rfl⟩ := hx
    exact (IntermediateField.mem_bot).mpr ⟨f y,rfl⟩
  have hBE : B ≤ E := by
    intro x hx
    obtain ⟨y,rfl⟩ := IntermediateField.mem_bot.mp (show x ∈ (⊥ : IntermediateField K₁ K₂) from hx)
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    have hh : σ ∈ (AlgEquiv.restrictNormalHom K₁).ker :=
      (Abelianization.commutator_subset_ker (AlgEquiv.restrictNormalHom K₁)) hσ
    have he : AlgEquiv.restrictNormalHom K₁ σ = 1 := hh
    change σ.restrictNormal K₁ = 1 at he
    rw [← AlgEquiv.restrictNormal_commutes σ K₁ y, he, AlgEquiv.one_apply]
  exact le_antisymm hEB hBE

end NumberField
