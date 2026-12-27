/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_19_KummerPower
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_NthRootSUnits
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public noncomputable section
universe u
open scoped NumberField
open IsDedekindDomain Polynomial
namespace NumberField.NFSKummer
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {n : ℕ} {S : Set (HeightOneSpectrum (𝓞 K))}

set_option maxHeartbeats 2200000 in
lemma ratio (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    {x y : L} (hy : y ≠ 0) (h : x ^ n = y ^ n) :
    ∃ d : K, d^n = 1 ∧ x = algebraMap K L d * y := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := hζ
  have hp := (mem_primitiveRoots hn).mp hζ
  have hxy : (x/y)^n = 1 := by rw [div_pow,h,div_self (pow_ne_zero _ hy)]
  obtain ⟨j,_,hj⟩ := (hp.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hxy
  refine ⟨ζ^j,by rw [← pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow],?_⟩
  rw [map_pow,hj,div_mul_cancel₀ _ hy]

set_option maxHeartbeats 2200000 in
lemma radical_data (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hL : IsNthRootSUnitsExtension n S L) :
    IsAbelianGalois K L ∧ (∀ σ : Gal(L/K), σ^n = 1) ∧
      kummerPowSubgroup (K := K) L n = Set.unit S K ⊔ (powMonoidHom n : Kˣ →* Kˣ).range := by
  let U := Set.unit S K
  choose b hb using hL.exists_pow_eq
  have hb0 (q : U) : b q ≠ 0 := by
    intro h
    exact (map_ne_zero (algebraMap K L)).mpr q.val.ne_zero
      ((hb q).symm.trans (by rw [h,zero_pow hn.ne']))
  have hAdj : IntermediateField.adjoin K (Set.range b) = ⊤ := by
    apply top_unique
    rw [← hL.adjoin_eq_top]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨q,hx⟩
    obtain ⟨d,_,hd⟩ := ratio hn hζ (hb0 q) (hx.trans (hb q).symm)
    rw [hd]
    exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin K _ ⟨q,rfl⟩)
  have hAdj' : Algebra.adjoin K (Set.range b) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra,hAdj];rfl
  have hnormal : Normal K L := by
    obtain ⟨ζ,hζ'⟩ := hζ
    have hp := ((mem_primitiveRoots hn).mp hζ').map_of_injective (algebraMap K L).injective
    refine normal_iff.mpr fun x => ⟨IsIntegral.of_finite K x,
      IntermediateField.splits_of_mem_adjoin K L (S := Set.range b) ?_ (by rw [hAdj];trivial)⟩
    rintro _ ⟨q,rfl⟩
    refine ⟨IsIntegral.of_finite _ _,?_⟩
    have hd : minpoly K (b q) ∣ X^n - C (q.val:K) := minpoly.dvd K _ (by simp [hb q])
    have hdm := Polynomial.map_dvd (algebraMap K L) hd
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at hdm
    exact (X_pow_sub_C_splits_of_isPrimitiveRoot hp (hb q)).of_dvd
      (X_pow_sub_C_ne_zero hn _) hdm
  letI : IsGalois K L := isGalois_iff.mpr ⟨inferInstance,hnormal⟩
  have hσ (σ : Gal(L/K)) (q : U) : ∃ d : K, d^n = 1 ∧ σ (b q) = algebraMap K L d * b q :=
    ratio hn hζ (hb0 q) (by rw [← map_pow,hb,AlgEquiv.commutes])
  letI : IsAbelianGalois K L := {
    is_comm.comm := fun σ τ ↦ by
      apply AlgEquiv.coe_toAlgHom_injective
      apply AlgHom.ext_of_adjoin_eq_top hAdj'
      rintro _ ⟨q,rfl⟩
      obtain ⟨d,_,hd⟩ := hσ σ q
      obtain ⟨f,_,hf⟩ := hσ τ q
      change σ (τ (b q)) = τ (σ (b q))
      rw [hf,hd,map_mul,AlgEquiv.commutes,hd,map_mul,AlgEquiv.commutes,hf]
      ring }
  have hpow (σ : Gal(L/K)) : σ ^ n = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hAdj'
    rintro _ ⟨q,rfl⟩
    obtain ⟨d,hdn,hd⟩ := hσ σ q
    have he (m : ℕ) : (σ^m) (b q) = (algebraMap K L d)^m * b q := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ,AlgEquiv.mul_apply,hd,map_mul,AlgEquiv.commutes,ih,pow_succ]; ring
    change (σ^n) (b q) = b q
    rw [he,← map_pow,hdn,map_one,one_mul]
  refine ⟨inferInstance,hpow,?_⟩
  let α (q : U) : Lˣ := Units.mk0 (b q) (hb0 q)
  let a : U → Kˣ := Subtype.val
  have hα (q : U) : Units.map (algebraMap K L).toMonoidHom (a q) = α q^n := Units.ext (hb q).symm
  rw [kummer_generated_aux hn α a hAdj hζ hpow hα]
  have ha : Set.range a = (U : Set Kˣ) := Subtype.range_val
  rw [ha,Subgroup.closure_eq,nthPowerSubgroup,← MonoidHom.range_eq_map,sup_comm]

end NumberField.NFSKummer
