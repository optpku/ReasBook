/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import NumberFields_Keune_2023.Ch20.Notation_20_22_Divisor
public import NumberFields_Keune_2023.Ch20.Lemma_20_17

open scoped nonZeroDivisors NumberField WithZero
open IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum

noncomputable section

universe u

namespace NumberField
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable def ideleToIdeal (K : Type u) [Field K] [NumberField K] :
    IdeleGroup K →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (FractionalIdeal.countEquiv K).symm.toMonoidHom.comp (ideleToDivisor K)

public theorem ideleToIdeal_apply (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) :
    ideleToIdeal K α = (FractionalIdeal.countEquiv K).symm (ideleToDivisor K α) :=
  rfl

public theorem ideleToIdeal_count (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K 𝔭 (ideleToIdeal K α : FractionalIdeal (𝓞 K)⁰ K) =
      ideleExponent K α 𝔭 :=
  by
    rw [← FractionalIdeal.countEquiv_apply,ideleToIdeal_apply,MulEquiv.apply_symm_apply]
    rfl

set_option maxHeartbeats 680000 in
public theorem ideleToIdeal_principalIdele_count (K : Type u) [Field K] [NumberField K]
    (x : Kˣ) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K 𝔭 (ideleToIdeal K (principalIdele K x) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.count K 𝔭 ((toPrincipalIdeal (𝓞 K) K x :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :=
  by
    rw [ideleToIdeal_count,ideleExponent_add_valuation,ideleComponentValuation]
    change -WithZero.log (Valued.v ((x:K) : 𝔭.adicCompletion K)) = _
    rw [𝔭.valuedAdicCompletion_eq_valuation',Modulus.valuation_toPrincipalIdeal,
      WithZero.log_exp,neg_neg]

public theorem ideleToIdeal_principalIdele (K : Type u) [Field K] [NumberField K]
    (x : Kˣ) :
    ideleToIdeal K (principalIdele K x) = toPrincipalIdeal (𝓞 K) K x :=
  by
    apply (FractionalIdeal.countEquiv K).injective
    apply Multiplicative.toAdd.injective
    ext p
    exact ideleToIdeal_principalIdele_count K x p

public theorem ideleToIdeal_principalIdele_mem_range (K : Type u) [Field K] [NumberField K]
    (x : Kˣ) :
    ideleToIdeal K (principalIdele K x) ∈ (toPrincipalIdeal (𝓞 K) K).range :=
  ⟨x,(ideleToIdeal_principalIdele K x).symm⟩

public theorem ideleToIdeal_map_range_le (K : Type u) [Field K] [NumberField K] :
    ((ideleToIdeal K).comp (principalIdele K)).range ≤ (toPrincipalIdeal (𝓞 K) K).range :=
  by
    rintro _ ⟨x,rfl⟩
    exact ideleToIdeal_principalIdele_mem_range K x

public theorem ideleToIdeal_range_principal_le (K : Type u) [Field K] [NumberField K] :
    (toPrincipalIdeal (𝓞 K) K).range ≤ (ideleToIdeal K).range :=
  by
    rintro _ ⟨x,rfl⟩
    exact ⟨principalIdele K x,ideleToIdeal_principalIdele K x⟩

set_option maxHeartbeats 680000 in
/-- Realize an ideal by an idèle which is literally 1 at every place of exponent zero
and at all infinite places. This choice also works for ideals prime to any given modulus. -/
public theorem exists_idele_of_ideal (K : Type u) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ a : IdeleGroup K, ideleToIdeal K a = I ∧
      (∀ p : HeightOneSpectrum (𝓞 K), FractionalIdeal.count K p I.val = 0 →
        (a : AdeleRing (𝓞 K) K).2 p = 1) ∧
      (∀ w, (a : AdeleRing (𝓞 K) K).1 w = 1) := by
  classical
  let n := (FractionalIdeal.countEquiv K I).toAdd
  have hex (p : HeightOneSpectrum (𝓞 K)) :
      ∃ y : p.adicCompletion K, Valued.v y = WithZero.exp (-n p) ∧ (n p = 0 → y = 1) := by
    by_cases h : n p = 0
    · exact ⟨1,by rw [h,neg_zero,WithZero.exp_zero,map_one],fun _ => rfl⟩
    obtain ⟨y,hy⟩ := p.valuedAdicCompletion_surjective K (WithZero.exp (-n p))
    exact ⟨y,hy,fun he => (h he).elim⟩
  choose y hy hu using hex
  have hn (p : HeightOneSpectrum (𝓞 K)) : y p ≠ 0 := by
    intro he
    have h := hy p
    rw [he,map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  have hall : ∀ᶠ p in Filter.cofinite, y p = 1 := by
    rw [Filter.eventually_cofinite]
    exact n.support.finite_toSet.subset fun p hp => Finsupp.mem_support_iff.mpr (mt (hu p) hp)
  let b : FiniteAdeleRing (𝓞 K) K := ⟨y,by
    filter_upwards [hall] with p hp
    rw [hp]
    exact one_mem _⟩
  let c : FiniteAdeleRing (𝓞 K) K := ⟨fun p => (y p)⁻¹,by
    filter_upwards [hall] with p hp
    rw [hp,inv_one]
    exact one_mem _⟩
  have h : b*c = 1 := by
    apply DFunLike.ext
    exact fun p => mul_inv_cancel₀ (hn p)
  let a : IdeleGroup K :=
    ⟨(1,b),(1,c),Prod.ext (one_mul _) h, Prod.ext (one_mul _) ((mul_comm c b).trans h)⟩
  refine ⟨a,?_,hu,fun _ => rfl⟩
  apply (FractionalIdeal.countEquiv K).injective
  apply Multiplicative.toAdd.injective
  ext p
  rw [FractionalIdeal.countEquiv_apply,ideleToIdeal_count,ideleExponent_add_valuation]
  change -WithZero.log (Valued.v (y p)) = n p
  rw [hy,WithZero.log_exp,neg_neg]

/-- Every invertible fractional ideal has an idèle representative. -/
public theorem ideleToIdeal_surjective (K : Type u) [Field K] [NumberField K] :
    Function.Surjective (ideleToIdeal K) :=
  fun I => (exists_idele_of_ideal K I).imp fun _ h => h.1

set_option maxHeartbeats 680000 in
public theorem ideleToIdeal_ker_mem_iff (K : Type u) [Field K] [NumberField K]
    {α : IdeleGroup K} :
    α ∈ (ideleToIdeal K).ker ↔
      α ∈ SIdeleSubgroup K (∅ : Set (HeightOneSpectrum (𝓞 K))) :=
  by
    constructor
    · intro h
      rw [MonoidHom.mem_ker] at h
      apply (mem_SIdeleSubgroup_empty_iff K).mpr
      intro p
      have hval (b : IdeleGroup K) (hb : ideleToIdeal K b = 1) :
          b.val.2 p ∈ p.adicCompletionIntegers K := by
        have he : ideleComponentValuation K b p = 1 :=
          (ideleExponent_eq_zero_iff K b p).mp (by
            rw [← ideleToIdeal_count,hb,Units.val_one,FractionalIdeal.count_one])
        exact he.le
      exact ⟨hval α h,hval α⁻¹ (by rw [map_inv,h,inv_one])⟩
    · intro h
      apply MonoidHom.mem_ker.mpr
      apply (FractionalIdeal.countEquiv K).injective
      apply Multiplicative.toAdd.injective
      ext p
      rw [FractionalIdeal.countEquiv_apply,ideleToIdeal_count,map_one]
      exact ideleExponent_eq_zero_of_mem_SIdeleSubgroup K h p

public theorem ideleToIdeal_ker (K : Type u) [Field K] [NumberField K] :
    (ideleToIdeal K).ker =
      SIdeleSubgroup K (∅ : Set (HeightOneSpectrum (𝓞 K))) :=
  SetLike.ext fun _ => ideleToIdeal_ker_mem_iff K

public theorem ideleToIdeal_isOpen_ker (K : Type u) [Field K] [NumberField K] :
    IsOpen ((ideleToIdeal K).ker : Set (IdeleGroup K)) :=
  by
    rw [ideleToIdeal_ker]
    exact sIdeleSubgroup_isOpen K _

end NumberField
