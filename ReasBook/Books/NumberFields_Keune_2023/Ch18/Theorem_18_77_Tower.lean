/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Corollary_17_116_Partition
public import NumberFields_Keune_2023.Ch18.Proposition_18_76
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Basic

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors
open IsDedekindDomain IntermediateField
namespace NumberField.Different
universe u v
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 610000 in
lemma split_powers {A B ι : Type*} [CommMonoid A] [CommGroupWithZero B]
    (f : A →* B) (I : ι → A) (n : ι → ℤ) (S : Finset ι) (hf : ∀ i, f (I i) ≠ 0) :
    (∏ i ∈ S, f (I i) ^ n i) = 1 ↔
    f (∏ i ∈ S, I i ^ (n i).toNat) = f (∏ i ∈ S, I i ^ (-n i).toNat) := by
  have he (i : ι) (hi : i ∈ S) : f (I i) ^ n i =
      f (I i) ^ (n i).toNat / f (I i) ^ (-n i).toNat := by
    conv_lhs =>
      rw [show n i = ((n i).toNat : ℤ) - ((-n i).toNat : ℤ) by omega]
    rw [zpow_sub₀ (hf i),zpow_natCast,zpow_natCast]
  simp only [map_prod,map_pow]
  rw [Finset.prod_congr rfl he,Finset.prod_div_distrib,div_eq_one_iff_eq
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf i))]

open scoped Classical in
lemma sum_coeff_zero {G : Type*} [Group G] [Fintype G] (n : Subgroup G →₀ ℤ)
    (hn : IsNormRelation n) : ∑ U ∈ n.support, n U = 0 := by
  unfold IsNormRelation at hn
  have h := congrArg (fun x : MonoidAlgebra ℤ G => x.coeff 1) hn
  simp only [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul,Finsupp.smul_apply,normElement_coeff,Subgroup.one_mem,
    if_true,MonoidAlgebra.coeff_zero,Finsupp.zero_apply] at h
  simpa using h

set_option maxHeartbeats 610000 in
open scoped Classical in
lemma constant_powers {B ι : Type*} [CommGroupWithZero B] (b : B) (hb : b ≠ 0)
    (S : Finset ι) (n : ι → ℤ) : (∏ i ∈ S, b ^ n i) = b ^ ∑ i ∈ S, n i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ hb,ih]

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]
local notation "𝔊" => Gal(L/K)
local notation "𝔡[" F "]" => Ideal.discriminant (𝓞 K) K F
local notation "𝔇[" H "]" => differentIdeal (𝓞 (fixedField H)) (𝓞 L)
local notation "𝓕[" F "]" => FractionalIdeal (𝓞 F)⁰ F

set_option maxHeartbeats 610000 in
lemma norm_diff_identity (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) :
    ∏ U ∈ n.support, (Ideal.relNorm (𝓞 K) 𝔇[U] : 𝓕[K]) ^ n U = 1 := by
  let f := (FractionalIdeal.coeIdealHom (𝓞 L)⁰ L).toMonoidHom
  let g := (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K).toMonoidHom.comp
    (Ideal.relNorm (𝓞 K) (S:=𝓞 L)).toMonoidHom
  let I (H : Subgroup 𝔊) := 𝔇[H]
  have h0 (H : Subgroup 𝔊) : I H ≠ 0 := differentIdeal_ne_bot
  have hf (H : Subgroup 𝔊) : f (I H) ≠ 0 :=
    mt FractionalIdeal.coeIdeal_eq_zero.mp (h0 H)
  have hg (H : Subgroup 𝔊) : g (I H) ≠ 0 :=
    mt FractionalIdeal.coeIdeal_eq_zero.mp (mt Ideal.relNorm_eq_bot_iff.mp (h0 H))
  have he := (split_powers f I n n.support hf).mp (normRelation_prod_differentIdeal_zpow_eq_one_18_76 n hn)
  exact (split_powers g I n n.support hg).mpr
    (congrArg g (FractionalIdeal.coeIdeal_injective (K:=L) he))

lemma discr_nonzero (F : Type u) [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F] :
    (𝔡[F] : 𝓕[K]) ≠ 0 := by
  apply mt FractionalIdeal.coeIdeal_eq_zero.mp
  rw [discriminant_eq_relNorm_differentIdeal (S:=𝓞 F)]
  exact mt Ideal.relNorm_eq_bot_iff.mp (different_nezero (𝓞 K) K F (𝓞 F))

set_option maxHeartbeats 610000 in
lemma discr_identity (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) :
    ∏ U ∈ n.support, (𝔡[↥(fixedField U)] : 𝓕[K]) ^ (n U * (Nat.card U : ℤ)) = 1 := by
  have h (U : Subgroup 𝔊) (_ : U ∈ n.support) :
      (𝔡[L] : 𝓕[K]) ^ n U =
        (Ideal.relNorm (𝓞 K) 𝔇[U] : 𝓕[K]) ^ n U *
        (𝔡[↥(fixedField U)] : 𝓕[K]) ^ (n U * (Nat.card U : ℤ)) := by
    rw [tower_factor U rfl,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow,
      mul_zpow,mul_comm (n U),zpow_mul,zpow_natCast]
  have ht := Finset.prod_congr rfl h
  rw [Finset.prod_mul_distrib,norm_diff_identity n hn,one_mul,
    constant_powers _ (discr_nonzero (K:=K) L),sum_coeff_zero n hn,zpow_zero] at ht
  exact ht.symm
end NumberField.Different
