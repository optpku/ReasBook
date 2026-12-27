/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Lemma_9_5_Generator
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public noncomputable section
open scoped NumberField
namespace NFCDF
open NumberField IsCyclotomicExtension Finset
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] [IsAbelianGalois ℚ L]
    {ζ : L}

open scoped Classical in
def weight (x : 𝓞 L) (σ : Gal(L/ℚ)) : ℕ :=
  if σ = 1 then 1 else Ideal.absNorm (Ideal.span ({x - σ • x} : Set (𝓞 L)))

-- The adjoin comparison changes the scalar ring in the tower.
set_option maxHeartbeats 2000000 in
lemma gen_tower {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A] (x : A)
    (h : Algebra.adjoin R {x} = ⊤) : Algebra.adjoin S {x} = ⊤ := by
  have he : Algebra.adjoin R {x} ≤ (Algebra.adjoin S {x}).restrictScalars R :=
    Algebra.adjoin_le (fun _ ht => Algebra.subset_adjoin ht)
  rw [h] at he
  exact top_unique fun y _ => he (show y ∈ (⊤ : Subalgebra R A) from trivial)

set_option maxHeartbeats 2000000 in
open scoped Classical in
include n in
lemma different (hζ : IsPrimitiveRoot ζ n) (F : IntermediateField ℚ L) :
    Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) =
      ∏ σ : F.fixingSubgroup, weight hζ.toInteger σ := by
  let x := hζ.toInteger
  have hI : Algebra.adjoin (𝓞 F) {x} = ⊤ := gen_tower (R := ℤ) _
    (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ)
  have hF : Algebra.adjoin F ({(x:L)} : Set L) = ⊤ := by
    change Algebra.adjoin F {ζ} = ⊤
    exact gen_tower (R := ℚ) _ (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζ)
  have h := conductor_mul_differentIdeal (𝓞 F) F L x hF
  rw [conductor_eq_top_of_adjoin_eq_top hI,Ideal.top_mul,NFUnique.derivProd L F x hF,
    ← Ideal.prod_span_singleton] at h
  rw [h,map_prod]
  let e := IntermediateField.fixingSubgroupEquiv F
  have he : ∏ σ : F.fixingSubgroup, weight hζ.toInteger σ =
      ∏ τ : Gal(L/F), weight x (e.symm τ) := by
    exact Fintype.prod_equiv e.toEquiv _ _ (fun i => by simp [x])
  rw [he,← Finset.prod_erase_mul _ _ (Finset.mem_univ (1:Gal(L/F)))]
  simp only [map_one,OneMemClass.coe_one,weight,if_true,mul_one]
  refine prod_congr rfl fun σ hσ => ?_
  have hn : (e.symm σ : Gal(L/ℚ)) ≠ 1 := by
    intro hc
    have ht : e.symm σ = 1 := Subtype.ext hc
    exact (mem_erase.mp hσ).1 (e.symm.injective (ht.trans (map_one e.symm).symm))
  rw [if_neg hn]
  rfl

open scoped Classical in
lemma discr_split (hζ : IsPrimitiveRoot ζ n) (F : IntermediateField ℚ L) :
    (discr L).natAbs = (∏ σ : F.fixingSubgroup, weight hζ.toInteger σ) *
      (discr F).natAbs ^ Module.finrank F L := by
  rw [← different hζ F]
  exact natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)

open scoped Classical in
lemma absolute (hζ : IsPrimitiveRoot ζ n) :
    (discr L).natAbs = ∏ σ : Gal(L/ℚ), weight hζ.toInteger σ := by
  have he := discr_split hζ (⊥ : IntermediateField ℚ L)
  rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ L),Rat.numberField_discr,
    Int.natAbs_one,one_pow,mul_one,IntermediateField.fixingSubgroup_bot] at he
  rw [he]
  exact Fintype.prod_equiv (Subgroup.topEquiv (G := Gal(L/ℚ))).toEquiv _ _ fun _ => rfl

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma complement (hζ : IsPrimitiveRoot ζ n) (F : IntermediateField ℚ L) :
    (discr F).natAbs ^ Module.finrank F L =
      ∏ σ ∈ univ.filter (fun σ : Gal(L/ℚ) => σ ∉ F.fixingSubgroup), weight hζ.toInteger σ := by
  have he := discr_split hζ F
  let w := weight hζ.toInteger
  have hn : (∏ σ : F.fixingSubgroup, w σ) ≠ 0 := fun h =>
    Int.natAbs_ne_zero.mpr (discr_ne_zero L) (by rw [he,h,zero_mul])
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
  rw [← he,absolute hζ,← prod_filter_mul_prod_filter_not univ (fun σ => σ ∈ F.fixingSubgroup)]
  congr 1
  exact (Finset.prod_subtype (p := fun σ : Gal(L/ℚ) => σ ∈ F.fixingSubgroup) (univ.filter (fun σ => σ ∈ F.fixingSubgroup)) (by simp) (weight hζ.toInteger))
end NFCDF
