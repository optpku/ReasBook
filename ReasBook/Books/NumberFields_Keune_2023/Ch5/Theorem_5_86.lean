/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import NumberFields_Keune_2023.Ch5.Lemma_5_85_CyclotomicUnits
public import Mathlib.Algebra.IsPrimePow

/-! # Theorem 5.51 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField.IsCMField

open scoped NumberField
open NumberField.Units

section CyclotomicUnitIndex

variable {F : Type*} [Field F] [NumberField F] [IsCMField F]

private theorem conj_root_inv {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    complexConj F ζ = ζ⁻¹ := by
  let u : (𝓞 F)ˣ := hζ.toInteger_isPrimitiveRoot.toRootsOfUnity
  have hu : u ∈ torsion F := by
    change u ∈ CommGroup.torsion _
    rw [CommGroup.mem_torsion]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,NeZero.pos _, (hζ.toInteger_isPrimitiveRoot.toRootsOfUnity).property⟩
  let t : torsion F := ⟨u,hu⟩
  have h := complexConj_torsion F t
  change complexConj F ζ = ζ⁻¹ at h
  exact h

private theorem conj_integer_root_mul {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    ringOfIntegersComplexConj F hζ.toInteger * hζ.toInteger = 1 := by
  apply RingOfIntegers.ext
  change complexConj F ζ * ζ = 1
  rw [conj_root_inv hζ, inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne m))]

private theorem conj_ratio_sub_one_mem {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (Q : Ideal (𝓞 F))
    (hz : ringOfIntegersComplexConj F hζ.toInteger - hζ.toInteger ∈ Q)
    (u : (𝓞 F)ˣ) : ((unitsMulComplexConjInv F u : torsion F) : (𝓞 F)ˣ).val - 1 ∈ Q := by
  let c := ringOfIntegersComplexConj F
  have hh (x : 𝓞 F) : Ideal.Quotient.mk Q (c x) = Ideal.Quotient.mk Q x := by
    have hx : x ∈ Algebra.adjoin ℤ {hζ.toInteger} := by
      rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
        obtain rfl : x = hζ.toInteger := Set.mem_singleton_iff.mp hx
        exact Ideal.Quotient.eq.mpr hz
    | algebraMap z => simp [c,algebraMap_int_eq]
    | add x y _ _ ihx ihy => simp only [map_add,ihx,ihy]
    | mul x y _ _ ihx ihy => simp only [map_mul,ihx,ihy]
  apply Ideal.Quotient.eq.mp
  rw [map_one]
  change Ideal.Quotient.mk Q ((u : 𝓞 F) * ((unitsComplexConj F u)⁻¹ : (𝓞 F)ˣ).val) = 1
  rw [map_mul,← hh (u : 𝓞 F)]
  change Ideal.Quotient.mk Q ((unitsComplexConj F u : (𝓞 F)ˣ) : 𝓞 F) *
    Ideal.Quotient.mk Q ((unitsComplexConj F u)⁻¹ : (𝓞 F)ˣ).val = 1
  rw [← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one]

private theorem conj_diff_mem_ideal {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (Q : Ideal (𝓞 F)) (h : hζ.toInteger - 1 ∈ Q) :
    ringOfIntegersComplexConj F hζ.toInteger - hζ.toInteger ∈ Q := by
  let z := hζ.toInteger
  let c := ringOfIntegersComplexConj F z
  have hh : c*z = 1 := conj_integer_root_mul hζ
  change c-z ∈ Q
  rw [show c-z = -(c*(z+1))*(z-1) by linear_combination z*hh]
  exact Ideal.mul_mem_left _ _ h

private theorem conj_diff_mem_ideal_sq {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (Q : Ideal (𝓞 F)) (h : hζ.toInteger - 1 ∈ Q) (h₂ : (2 : 𝓞 F) ∈ Q) :
    ringOfIntegersComplexConj F hζ.toInteger - hζ.toInteger ∈ Q^2 := by
  let z := hζ.toInteger
  let c := ringOfIntegersComplexConj F z
  have hh : c*z = 1 := conj_integer_root_mul hζ
  have hz : z+1 ∈ Q := by
    convert Ideal.add_mem _ h h₂ using 1
    ring
  change c-z ∈ Q^2
  rw [show c-z = -c*((z-1)*(z+1)) by linear_combination z*hh]
  exact Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul h hz)

private theorem indexRealUnits_primePow_eq_one (p k : ℕ) [Fact p.Prime]
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ F] (hn : 2 < p ^ (k + 1)) :
    indexRealUnits F = 1 := by
  classical
  let n := p^(k+1)
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ζ := IsCyclotomicExtension.zeta n ℚ F
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ F
  let q : Ideal (𝓞 F) := Ideal.span {hζ.toInteger - 1}
  haveI : q.IsPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one p k hζ
  haveI : q.LiesOver (Ideal.span {(p:ℤ)}) := IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one p k hζ
  have hq0 : q ≠ ⊥ := IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot p k hζ
  have hzq : hζ.toInteger - 1 ∈ q := Ideal.subset_span (Set.mem_singleton _)
  rcases indexRealUnits_eq_one_or_two F with h | h
  · exact h
  obtain ⟨u,hu⟩ := (indexRealUnits_eq_two_iff F).1 h
  let ξ := unitsMulComplexConjInv F u
  let a : 𝓞 F := ((ξ : (𝓞 F)ˣ) : 𝓞 F)
  have horder : orderOf ξ = torsionOrder F := orderOf_eq_card_of_zpowers_eq_top hu
  have hprim : IsPrimitiveRoot a (torsionOrder F) := by
    change IsPrimitiveRoot (((ξ : (𝓞 F)ˣ) : 𝓞 F)) (torsionOrder F)
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.coe_submonoidClass_iff, IsPrimitiveRoot.iff_orderOf]
    exact horder
  have hcard := IsCyclotomicExtension.Rat.torsionOrder_eq (n := n) (K := F)
  by_cases hp₂ : p = 2
  · have hEven : Even n := by
      dsimp [n]
      rw [hp₂,pow_succ]
      exact even_two.mul_left _
    rw [if_pos hEven] at hcard
    have htwo : (2 : 𝓞 F) ∈ q := by
      rw [← show (p : 𝓞 F) = 2 by simp [hp₂]]
      exact IsCyclotomicExtension.Rat.p_mem_span_zeta_sub_one p k hζ
    have hqSq := conj_ratio_sub_one_mem hζ (q^2) (conj_diff_mem_ideal_sq hζ q hzq htwo) u
    have hpra : IsPrimitiveRoot (a : F) n := (hcard ▸ hprim).map_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 F) F)
    have hto : hpra.toInteger = a := by apply RingOfIntegers.ext; rfl
    have heq : q = Ideal.span {a - 1} := by
      rw [IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver p k F hpra q, hto]
    have hle : q ≤ q^2 := by
      conv_lhs => rw [heq]
      apply Ideal.span_le.mpr
      rintro b (rfl : b = a-1)
      simpa [a,ξ] using hqSq
    exact False.elim ((Ideal.pow_lt_self q hq0 Ideal.IsPrime.ne_top' 2 (by decide)).not_ge hle)
  · have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp₂
    have hOdd : Odd n := hpOdd.pow
    rw [if_neg (Nat.not_even_iff_odd.mpr hOdd)] at hcard
    have hq' := conj_ratio_sub_one_mem hζ q (conj_diff_mem_ideal hζ q hzq) u
    have hap : IsPrimitiveRoot a (2*n) := hcard ▸ hprim
    have hm : a^n = -1 := IsPrimitiveRoot.eq_neg_one_of_two_right
      (hap.pow (by omega : 0 < 2*n) (a := n) (b := 2) (by omega))
    have ha : Ideal.Quotient.mk q a = 1 := by
      exact Ideal.Quotient.eq.mpr (by simpa [a,ξ] using hq')
    have hq'': Ideal.Quotient.mk q (-1 : 𝓞 F) = 1 := by
      rw [← hm,map_pow,ha,one_pow]
    have h2q : (2 : 𝓞 F) ∈ q := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp only [map_neg,map_one] at hq''
      rw [← one_add_one_eq_two,map_add,map_one]
      linear_combination -hq''
    have hdiv : (p:ℤ) ∣ 2 :=
      (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff p k hζ).1 (Ideal.mem_span_singleton.mp (by simpa [q] using h2q))
    have hdiv' : p ∣ 2 := by exact_mod_cast hdiv
    exact False.elim (hp₂ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 hdiv'))

omit [NumberField F] [IsCMField F] in
private theorem neg_primitive_even {m : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (hm : 4 ∣ m) : IsPrimitiveRoot (-ζ) m := by
  have hmEven : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hm)
  constructor
  · rw [hmEven.neg_pow,hζ.pow_eq_one]
  · intro j hj
    obtain he | ho := Nat.even_or_odd j
    · exact hζ.dvd_of_pow_eq_one _ (by simpa [he.neg_pow] using hj)
    · have hsq : (-ζ)^(2*j) = 1 := by
        rw [mul_comm 2 j,pow_mul,hj,one_pow]
      have hEven : Even (2*j) := even_two.mul_right _
      rw [hEven.neg_pow] at hsq
      have hd : m ∣ 2*j := hζ.dvd_of_pow_eq_one _ hsq
      have : 4 ∣ 2*j := hm.trans hd
      have : 2 ∣ j := by omega
      exact False.elim ((Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr this))

omit [IsCMField F] in
private theorem neg_primitive_odd {m : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) : IsPrimitiveRoot (-ζ) (2*m) := by
  rw [IsPrimitiveRoot.iff_orderOf,neg_eq_neg_one_mul,
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
  · simp [← hζ.eq_orderOf]
  · simp [← hζ.eq_orderOf,hm]

end CyclotomicUnitIndex

theorem indexRealUnits_cyclotomicField_of_isPrimePow (m : ℕ) (hm : 2 < m) (h4 : m % 4 ≠ 2)
    (h : IsPrimePow m) [IsCMField (CyclotomicField m ℚ)] :
    indexRealUnits (CyclotomicField m ℚ) = 1 := by
  obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff m).1 h
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  letI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero ((p^(k+1):ℕ):ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)⟩
  letI : IsCyclotomicExtension {p^(k+1)} ℚ (CyclotomicField (p^(k+1)) ℚ) := CyclotomicField.isCyclotomicExtension _ _
  exact indexRealUnits_primePow_eq_one (F := CyclotomicField (p^(k+1)) ℚ) p k hm

theorem indexRealUnits_cyclotomicField_of_not_isPrimePow (m : ℕ) (hm : 2 < m) (h4 : m % 4 ≠ 2)
    (h : ¬ IsPrimePow m) [IsCMField (CyclotomicField m ℚ)] :
    indexRealUnits (CyclotomicField m ℚ) = 2 := by
  classical
  let F := CyclotomicField m ℚ
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero ((m:ℕ):ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  letI : IsCyclotomicExtension {m} ℚ F := CyclotomicField.isCyclotomicExtension m ℚ
  let ζ := IsCyclotomicExtension.zeta m ℚ F
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ F
  have hU := hζ.isUnit_one_sub_toInteger (by omega) h
  let u : (𝓞 F)ˣ := hU.unit
  let t := unitsMulComplexConjInv F u
  have hu : (u : F) = 1 - ζ := by
    change ((hU.unit : (𝓞 F)ˣ) : F) = _
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, hU.unit_spec]
    simp
  have hcalc : (((t : (𝓞 F)ˣ) : 𝓞 F) : F) = -ζ := by
    dsimp [t]
    rw [unitsMulComplexConjInv_apply]
    simp only [Units.val_mul, map_mul, map_units_inv]
    change (u : F) * (complexConj F (u : F))⁻¹ = -ζ
    rw [hu,map_sub,map_one,conj_root_inv hζ]
    have hne : ζ ≠ 0 := hζ.ne_zero (by omega)
    have hne' : ζ ≠ 1 := hζ.ne_one (by omega)
    have hden : 1 - ζ⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr hne'))
    apply (mul_inv_eq_iff_eq_mul₀ hden).2
    rw [mul_sub,mul_one,neg_mul,mul_inv_cancel₀ hne]
    ring
  have hcard := IsCyclotomicExtension.Rat.torsionOrder_eq (n := m) (K := F)
  have hp : IsPrimitiveRoot (((t : (𝓞 F)ˣ) : 𝓞 F) : F) (torsionOrder F) := by
    rw [hcalc,hcard]
    rcases Nat.even_or_odd m with he | ho
    · rw [if_pos he]
      exact neg_primitive_even hζ (by have he' := even_iff_two_dvd.mp he; omega)
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
      exact neg_primitive_odd hζ ho
  have ht : IsPrimitiveRoot t (torsionOrder F) := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff]
    exact hp.of_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F)
  apply (indexRealUnits_eq_two_iff F).2
  refine ⟨u,?_⟩
  apply (Subgroup.card_eq_iff_eq_top _).1
  rw [Nat.card_zpowers, ← ht.eq_orderOf]
  rfl

end NumberField.IsCMField
