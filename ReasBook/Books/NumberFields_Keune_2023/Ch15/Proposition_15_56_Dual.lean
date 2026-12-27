/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Balance
public import NumberFields_Keune_2023.Ch15.Proposition_15_38

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Subgroup _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L] {n : ℕ}

set_option maxHeartbeats 1800000 in
lemma radical_index (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hpow : ∀ σ : Gal(L/K), σ^n = 1) (H : Subgroup Gal(L/K)) :
    (powMonoidHom n : Kˣ →* Kˣ).range.relIndex
      (kummerPowSubgroup (K := K) (fixedField H) n) = H.index := by
  let E := fixedField H
  have he (σ : Gal(E/K)) : σ ^ n = 1 := by
    obtain ⟨τ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
    rw [← map_pow,hpow,map_one]
  have hζ' : (primitiveRoots n E).Nonempty := by
    obtain ⟨ζ,hζ⟩ := hζ
    exact ⟨_,(mem_primitiveRoots hn).mpr (((mem_primitiveRoots hn).mp hζ).map_of_injective
      (algebraMap K E).injective)⟩
  let e := (kummer_duality hn.ne' hζ he).choose
  let d := (NFSKummer.root_dual hn hζ' he).some
  have hs : (AlgEquiv.restrictNormalHom E : Gal(L/K) →* Gal(E/K)).ker = H :=
    E.restrictNormalHom_ker.trans (fixingSubgroup_fixedField H)
  refine (Nat.card_congr (e.trans d).toEquiv).trans ?_
  have hi := congrArg Subgroup.index hs
  rw [Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective _
    (AlgEquiv.restrictNormalHom_surjective L),Nat.card_congr Subgroup.topEquiv.toEquiv] at hi
  exact hi

lemma index_estimate {D : Type*} [CommGroup D] (P T U R : Subgroup D)
    (hp : P ≤ T) (hu : U ≤ R) (hr : P.relIndex R ≠ 0) :
    T.relIndex U ≤ P.relIndex R := by
  have h := relIndex_le_of_le_right (H := P) hu hr
  exact (relIndex_le_of_le_left hp (mt (relIndex_eq_zero_of_le_right hu) hr)).trans h

set_option maxHeartbeats 1800000 in
lemma radical_le {D : Type*} [CommGroup D] (P T U R A : Subgroup D)
    (hp : P ≤ T) (hu : U ≤ R) (hr : P.relIndex R ≠ 0)
    (h1 : U ≤ A) (h2 : P ≤ A) (h3 : P ≤ R)
    (he : P.relIndex R ≤ T.relIndex U) : R ≤ A := by
  have hs : P ⊔ U ≤ R := sup_le h3 hu
  have h := relIndex_mul_relIndex P (P ⊔ U) R le_sup_left hs
  rw [relIndex_sup_left] at h
  have hl := relIndex_le_of_le_left hp (mt (relIndex_eq_zero_of_le_right hu) hr)
  have hu' := le_antisymm (relIndex_le_of_le_right hu hr) (he.trans hl)
  rw [hu'] at h
  have ht := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr)
    (h.trans (Nat.mul_one _).symm)
  exact (relIndex_eq_one.mp ht).trans (sup_le h2 h1)

set_option maxHeartbeats 1800000 in
lemma matching (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hpow : ∀ σ : Gal(L/K), σ^n = 1) (A B W : Subgroup Kˣ)
    (f : Kˣ →* Gal(L/K)) (hf : Function.Surjective f) (hw : W ≤ f.ker) (hh : A ⊔ B = ⊤)
    (hi : (A ⊓ B).index = (A ⊓ B).relIndex W * (A ⊓ B).relIndex W)
    (hnz : 0 < (A ⊓ B).relIndex W)
    (hp : (powMonoidHom n : Kˣ →* Kˣ).range ≤ A ⊓ B)
    (hu : A ⊓ W ≤ kummerPowSubgroup (K := K) (fixedField (B.map f)) n)
    (hv : B ⊓ W ≤ kummerPowSubgroup (K := K) (fixedField (A.map f)) n) :
    kummerPowSubgroup (K := K) (fixedField (B.map f)) n ≤ A := by
  have hr (H : Subgroup Gal(L/K)) := (radical_index hn hζ hpow H).trans_ne
    Subgroup.index_ne_zero_of_finite
  have hx := (index_estimate _ _ _ _ hp hu (hr _)).trans_eq (radical_index hn hζ hpow _)
  have hy := (index_estimate _ _ _ _ hp hv (hr _)).trans_eq (radical_index hn hζ hpow _)
  refine radical_le _ _ _ _ _ hp hu (hr _) inf_le_left (hp.trans inf_le_left) ?_
    ((radical_index hn hζ hpow _).trans (balance A B W f hf hw hh hi hnz hx hy)).le
  rintro a ⟨b,rfl⟩
  apply (mem_kummerPowSubgroup_iff_pow_mem_range _ n _).mpr
  exact ⟨_, (map_pow _ (b : K) n).symm⟩

end NumberField.NFSplit
