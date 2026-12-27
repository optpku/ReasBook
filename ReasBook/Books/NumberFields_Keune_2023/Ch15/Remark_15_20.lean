/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_19_KummerPower
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Theorem 15.12 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

universe u

open scoped IsMulCommutative
open Polynomial

private theorem radical_ratio {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {x y : L} (hy : y ≠ 0)
    (h : x ^ n = y ^ n) : ∃ c : K, x = algebraMap K L c * y := by
  have hxy : (x/y)^n = 1 := by rw [div_pow,h,div_self (pow_ne_zero _ hy)]
  obtain ⟨j,_,hj⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hxy
  refine ⟨ζ^j, ?_⟩
  rw [map_pow,hj,div_mul_cancel₀ _ hy]

private theorem kummer_radicals_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] {n : ℕ} (hn : 0 < n)
    (hζ : (primitiveRoots n K).Nonempty) (hpow : ∀ σ : Gal(L/K), σ^n = 1) :
    IntermediateField.adjoin K {b : L | ∃ a : kummerPowSubgroup (K := K) L n,
      b ^ n = algebraMap K L ((a.val : Kˣ) : K)} = ⊤ := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  let G := Gal(L/K)
  let A := kummerPowSubgroup (K := K) L n
  let P : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range
  let S := IntermediateField.adjoin K {b : L | ∃ a : A,
      b ^ n = algebraMap K L ((a.val : Kˣ) : K)}
  obtain ⟨e,he⟩ := kummer_duality hn.ne' hζ hpow
  obtain ⟨ζ,hζ'⟩ := hζ
  letI : HasEnoughRootsOfUnity L n := ⟨⟨algebraMap K L ζ,
    ((mem_primitiveRoots hn).mp hζ').map_of_injective (algebraMap K L).injective⟩, inferInstance⟩
  letI : HasEnoughRootsOfUnity L (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd L (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpow)
  have hS : S.fixingSubgroup = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    by_contra! hσ1
    obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G L hσ1
    let χ' : G →* rootsOfUnity n L := {
      toFun := fun τ ↦ ⟨χ τ, by rw [mem_rootsOfUnity, ← map_pow, hpow τ, map_one]⟩
      map_one' := Subtype.ext χ.map_one
      map_mul' := fun τ ρ ↦ Subtype.ext (χ.map_mul τ ρ) }
    obtain ⟨q,hq⟩ := e.surjective χ'
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (P.subgroupOf A) q
    obtain ⟨b,hb⟩ := (mem_kummerPowSubgroup_iff L n a.val).mp a.property
    have hb' : (b:L)^n = algebraMap K L (a.val:Kˣ) := congrArg (fun x : Lˣ ↦ (x:L)) hb.symm
    have hbS : (b:L) ∈ S := IntermediateField.subset_adjoin K _ ⟨a,hb'⟩
    have hh := (IntermediateField.mem_fixingSubgroup_iff S σ).mp hσ (b:L) hbS
    apply hχ
    apply Units.ext
    have hf := he a b hb.symm σ
    change ((e (QuotientGroup.mk a) σ : Lˣ) : L) = _ at hf
    rw [show e (QuotientGroup.mk a) = χ' from hq,hh,div_self (Units.ne_zero b)] at hf
    exact hf
  change S = ⊤
  rw [← IsGalois.fixedField_fixingSubgroup S,hS,IntermediateField.fixedField_bot]

private theorem kummer_adjoin_radicals_info {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (hζ : (primitiveRoots n K).Nonempty) (A : Subgroup Kˣ)
    (hPA : (powMonoidHom n : Kˣ →* Kˣ).range ≤ A)
    (hfin : Finite (A ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range).subgroupOf A)) :
    let E := IntermediateField.adjoin K {b : AlgebraicClosure K |
      ∃ a : A, b ^ n = algebraMap K (AlgebraicClosure K) ((a.val : Kˣ) : K)}
    FiniteDimensional K E ∧ IsAbelianGalois K E ∧
      (∀ σ : Gal(E/K), σ^n = 1) ∧ kummerPowSubgroup (K := K) (↥E) n = A := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ'⟩ := hζ
  have hprim := (mem_primitiveRoots hn).mp hζ'
  letI := hprim.neZero'
  let L := AlgebraicClosure K
  let P : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range
  let U := A ⧸ P.subgroupOf A
  letI : Finite U := hfin
  let π := QuotientGroup.mk' (P.subgroupOf A)
  choose c hc using (QuotientGroup.mk'_surjective (P.subgroupOf A))
  change ∀ q : U, π (c q) = q at hc
  let a (q : U) : Kˣ := (c q).val
  choose β hβ using fun q : U ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap K L (a q : K)) hn
  have hβ0 (q : U) : β q ≠ 0 := fun h ↦ ((map_ne_zero (algebraMap K L)).mpr (Units.ne_zero (a q)))
    (by rw [← hβ q, h, zero_pow hn.ne'])
  have hrep (x : A) : ∃ d : Kˣ, x.val = a (π x) * d ^ n := by
    have h := QuotientGroup.eq_iff_div_mem.mp (hc (π x)).symm
    change x.val / a (π x) ∈ P at h
    obtain ⟨d,hd⟩ := h
    refine ⟨d,?_⟩
    change d^n = x.val / a (π x) at hd
    rw [hd, mul_comm, div_mul_cancel]
  let S : Set L := {b | ∃ x : A, b ^ n = algebraMap K L (x.val : Kˣ)}
  let E := IntermediateField.adjoin K (Set.range β)
  have hβE (q : U) : β q ∈ E := IntermediateField.subset_adjoin K _ ⟨q,rfl⟩
  have hE : IntermediateField.adjoin K S = E := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro x ⟨r,hr⟩
      obtain ⟨d,hd⟩ := hrep r
      have hy : x^n = (β (π r) * algebraMap K L (d:K))^n := by
        rw [mul_pow,hβ,← map_pow,← map_mul]
        exact hr.trans (congrArg (fun z : Kˣ ↦ algebraMap K L (z:K)) hd)
      obtain ⟨t,ht⟩ := radical_ratio hprim (mul_ne_zero (hβ0 _) ((map_ne_zero (algebraMap K L)).mpr (Units.ne_zero d))) hy
      rw [ht]
      exact E.mul_mem (E.algebraMap_mem _) (E.mul_mem (hβE _) (E.algebraMap_mem _))
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨q,rfl⟩
      exact IntermediateField.subset_adjoin K S ⟨c q,hβ q⟩
  change FiniteDimensional K (IntermediateField.adjoin K S) ∧ _
  rw [hE]
  letI : Finite (Set.range β) := Set.finite_range β
  letI : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin (fun _ _ ↦ Algebra.IsIntegral.isIntegral _)
  have hsep : Algebra.IsSeparable K E := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable K L).mpr
    rintro _ ⟨q,rfl⟩
    apply (separable_X_pow_sub_C (n := n) (a q : K) (NeZero.ne _) (Units.ne_zero (a q))).of_dvd
    apply minpoly.dvd K (β q)
    simp [hβ q]
  have hnormal : Normal K E := by
    apply (IntermediateField.normal_iff_forall_map_le).mpr
    intro σ
    change (IntermediateField.adjoin K (Set.range β)).map σ ≤ E
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
    have hs : σ (β q) ^ n = (β q)^n := by rw [← map_pow,hβ,AlgHom.commutes]
    obtain ⟨d,hd⟩ := radical_ratio hprim (hβ0 q) hs
    rw [hd]
    exact E.mul_mem (E.algebraMap_mem _) (hβE q)
  letI : IsGalois K E := isGalois_iff.mpr ⟨hsep,hnormal⟩
  let b (q : U) : E := ⟨β q,hβE q⟩
  have hb (q : U) : b q ^ n = algebraMap K E (a q : K) := by apply Subtype.ext; exact hβ q
  have hb0 (q : U) : b q ≠ 0 := fun h ↦ hβ0 q (congrArg (fun x : E ↦ (x:L)) h)
  have hAdj : IntermediateField.adjoin K (Set.range b) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map]
    have he : E.val '' Set.range b = Set.range β := by
      ext x; constructor
      · rintro ⟨_,⟨q,rfl⟩,rfl⟩; exact ⟨q,rfl⟩
      · rintro ⟨q,rfl⟩; exact ⟨b q,⟨q,rfl⟩,rfl⟩
    rw [he]
    exact (IntermediateField.lift_top K E).symm
  have hAdj' : Algebra.adjoin K (Set.range b) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra,hAdj]; rfl
  have hσ (σ : Gal(E/K)) (q : U) : ∃ d : K, d^n = 1 ∧ σ (b q) = algebraMap K E d * b q := by
    have he : (σ (b q))^n = (b q)^n := by rw [← map_pow,hb,AlgEquiv.commutes]
    obtain ⟨d,hd⟩ := radical_ratio hprim (hb0 q) he
    refine ⟨d,(algebraMap K E).injective ?_,hd⟩
    rw [map_one, map_pow]
    rw [hd,mul_pow] at he
    exact mul_left_cancel₀ (pow_ne_zero n (hb0 q)) (by simpa [mul_comm] using he)
  letI : IsAbelianGalois K E := {
    is_comm.comm := fun σ τ ↦ by
      apply AlgEquiv.coe_toAlgHom_injective
      apply AlgHom.ext_of_adjoin_eq_top hAdj'
      rintro _ ⟨q,rfl⟩
      obtain ⟨d,_,hd⟩ := hσ σ q
      obtain ⟨f,_,hf⟩ := hσ τ q
      change σ (τ (b q)) = τ (σ (b q))
      rw [hf,hd,map_mul,AlgEquiv.commutes,hd,map_mul,AlgEquiv.commutes,hf]
      ring }
  have hpow (σ : Gal(E/K)) : σ ^ n = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hAdj'
    rintro _ ⟨q,rfl⟩
    obtain ⟨d,hdn,hd⟩ := hσ σ q
    have he (m : ℕ) : (σ^m) (b q) = (algebraMap K E d)^m * b q := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ,AlgEquiv.mul_apply,hd,map_mul,AlgEquiv.commutes,ih,pow_succ]; ring
    change (σ^n) (b q) = b q
    rw [he,← map_pow,hdn,map_one,one_mul]
  refine ⟨inferInstance,inferInstance,hpow,?_⟩
  let α (q : U) : Eˣ := Units.mk0 (b q) (hb0 q)
  have hα (q : U) : Units.map (algebraMap K E).toMonoidHom (a q) = α q^n := Units.ext (hb q).symm
  rw [kummer_generated_aux hn α a hAdj ⟨ζ,hζ'⟩ hpow hα]
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨d,_,rfl⟩; exact hPA ⟨d,rfl⟩
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨q,rfl⟩; exact (c q).property
  · intro x hx
    obtain ⟨d,hd⟩ := hrep ⟨x,hx⟩
    have hm : a (π ⟨x,hx⟩) * d^n ∈ nthPowerSubgroup n (⊤ : Subgroup Kˣ) ⊔ Subgroup.closure (Set.range a) := by
      rw [mul_comm]
      exact Subgroup.mul_mem_sup ⟨d,Subgroup.mem_top _,rfl⟩ (Subgroup.subset_closure ⟨_,rfl⟩)
    exact (show x = _ from hd).symm ▸ hm

/-- Kummer correspondence inside a fixed algebraic closure. The exponent of
the Galois group divides `n`; in particular the trivial extension corresponds
to the subgroup of `n`-th powers. Finiteness refers to the quotient of `A` by
that subgroup. -/
theorem exists_kummerCorrespondence {K : Type u} [Field K] {n : ℕ}
    (hn : n ≠ 0) (hζ : (primitiveRoots n K).Nonempty) :
    let P : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range
    ∃ e :
        {E : IntermediateField K (AlgebraicClosure K) //
          FiniteDimensional K E ∧ IsAbelianGalois K E ∧
            ∀ σ : E ≃ₐ[K] E, σ ^ n = 1} ≃
        {A : Subgroup Kˣ // P ≤ A ∧ Finite (A ⧸ P.subgroupOf A)},
      (∀ E, (e E).val = kummerPowSubgroup (K := K) (↥E.val) n) ∧
        ∀ A, (e.symm A).val = IntermediateField.adjoin K
          {b : AlgebraicClosure K |
            ∃ a : A.val, b ^ n = algebraMap K (AlgebraicClosure K) ((a.val : Kˣ) : K)} := by
  classical
  letI : NeZero n := ⟨hn⟩
  let L := AlgebraicClosure K
  let P : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range
  let Dom := {E : IntermediateField K L // FiniteDimensional K E ∧ IsAbelianGalois K E ∧
    ∀ σ : Gal(E/K), σ^n = 1}
  let Cod := {A : Subgroup Kˣ // P ≤ A ∧ Finite (A ⧸ P.subgroupOf A)}
  let Φ (E : Dom) : Cod := by
    letI := E.property.1
    letI := E.property.2.1
    let A := kummerPowSubgroup (K := K) (↥E.val) n
    have hPA : P ≤ A := by
      rintro _ ⟨d,rfl⟩
      exact ⟨Units.map (algebraMap K E.val).toMonoidHom d,Subgroup.mem_top _,(map_pow _ _ _).symm⟩
    have hfin : Finite (A ⧸ P.subgroupOf A) := by
      obtain ⟨e,_⟩ := kummer_duality hn hζ E.property.2.2
      letI : Finite ((Gal(E.val/K)) →* rootsOfUnity n E.val) :=
        Finite.of_injective _ DFunLike.coe_injective
      exact Finite.of_injective e e.injective
    exact ⟨A,hPA,hfin⟩
  let Ψ (A : Cod) : Dom := by
    have h := kummer_adjoin_radicals_info (Nat.pos_of_ne_zero hn) hζ A.val A.property.1 A.property.2
    exact ⟨IntermediateField.adjoin K {b : L | ∃ a : A.val,
       b ^ n = algebraMap K L ((a.val : Kˣ) : K)},h.1,h.2.1,h.2.2.1⟩
  have hleft : Function.LeftInverse Ψ Φ := by
    intro E
    apply Subtype.ext
    letI := E.property.1
    letI := E.property.2.1
    let A := kummerPowSubgroup (K := K) (↥E.val) n
    let R : Set L := {b | ∃ a : A, b^n = algebraMap K L ((a.val : Kˣ) : K)}
    change IntermediateField.adjoin K R = E.val
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro x ⟨a,ha⟩
      obtain ⟨y,hy⟩ := (mem_kummerPowSubgroup_iff (↥E.val) n a.val).mp a.property
      obtain ⟨ζ,hζ'⟩ := hζ
      have hprim := (mem_primitiveRoots (Nat.pos_of_ne_zero hn)).mp hζ'
      have hx : x^n = ((y : E.val):L)^n := by
        have hh : algebraMap K E.val (a.val:Kˣ) = (y:E.val)^n := congrArg (fun z : E.valˣ ↦ (z:E.val)) hy
        calc
          x^n = algebraMap K L (a.val:Kˣ) := ha
          _ = E.val.val (algebraMap K E.val (a.val:Kˣ)) := (AlgHom.commutes E.val.val _).symm
          _ = E.val.val ((y:E.val)^n) := congrArg E.val.val hh
          _ = _ := map_pow E.val.val _ _
      have hy0 : ((y : E.val):L) ≠ 0 := fun he ↦ Units.ne_zero y (Subtype.ext he)
      obtain ⟨c,hc⟩ := radical_ratio hprim hy0 hx
      rw [hc]
      exact E.val.mul_mem (E.val.algebraMap_mem c) (y : E.val).2
    · let T : Set E.val := {b | ∃ a : A, b^n = algebraMap K E.val ((a.val:Kˣ):K)}
      have hT : IntermediateField.adjoin K T = ⊤ := kummer_radicals_adjoin (Nat.pos_of_ne_zero hn) hζ E.property.2.2
      have hmap : E.val.val '' T ⊆ R := by
        rintro x ⟨y,⟨a,ha⟩,rfl⟩
        exact ⟨a, by rw [← map_pow,ha]; exact AlgHom.commutes E.val.val _⟩
      calc
        E.val = (IntermediateField.adjoin K T).map E.val.val := by rw [hT]; exact (IntermediateField.lift_top K E.val).symm
        _ = IntermediateField.adjoin K (E.val.val '' T) := IntermediateField.adjoin_map _ _ _
        _ ≤ _ := IntermediateField.adjoin.mono K (E.val.val '' T) R hmap
  have hright : Function.RightInverse Ψ Φ := by
    intro A
    apply Subtype.ext
    exact (kummer_adjoin_radicals_info (Nat.pos_of_ne_zero hn) hζ A.val A.property.1 A.property.2).2.2.2
  exact ⟨⟨Φ,Ψ,hleft,hright⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩

end NumberField
