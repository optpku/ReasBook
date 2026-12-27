/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.ComputeDegree
public import NumberFields_Keune_2023.Ch4.Example_4_116_Reduced
public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced
public import NumberFields_Keune_2023.Ch4.Remark_4_136_TypeB
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

open Polynomial

namespace RealQuadratic

theorem Reduced.trace_toReal {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (γ : Reduced (fieldDisc m)) : γ.toReal + RealQuadratic.conj γ.toReal = -(γ.b : ℝ) / γ.a := by
  have hn : ¬ IsSquare m := by
    rintro ⟨x,hx⟩
    have hu := hsf x (by rw [hx])
    have := Nat.isUnit_iff.mp hu
    simp [this] at hx; omega
  have hmreal : Irrational (Real.sqrt (m : ℝ)) := irrational_sqrt_natCast_iff.mpr hn
  have hD : 0 ≤ (fieldDisc m : ℝ) := by unfold fieldDisc; split <;> positivity
  have hirr : Irrational (Real.sqrt (fieldDisc m : ℝ)) := by
    unfold fieldDisc
    split
    · simpa using hmreal
    · push_cast
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt (4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rintro ⟨q,hq⟩
      exact hmreal ⟨q/2, by push_cast; linarith⟩
  have ha : (γ.a : ℝ) ≠ 0 := by exact_mod_cast γ.a_pos.ne'
  have hx : Irrational γ.toReal := by
    rintro ⟨q,hq⟩
    apply hirr
    refine ⟨2*(γ.a : ℚ)*q+γ.b, ?_⟩
    have hh := (eq_div_iff (by positivity : 2*(γ.a : ℝ) ≠ 0)).mp hq
    push_cast
    linarith only [hh]
  let P : ℚ[X] := X^2 + (C ((γ.b : ℚ)/γ.a) * X + C ((γ.c : ℚ)/γ.a))
  have hmon : P.Monic := by
    apply monic_X_pow_add
    compute_degree
    norm_num
  have hdeg : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
  have hzero : aeval γ.toReal P = 0 := by
    have hdisc : (γ.b : ℝ)^2 - 4*(γ.a : ℝ)*γ.c = fieldDisc m := by exact_mod_cast γ.disc_eq
    have hs := Real.sq_sqrt hD
    simp [P,Reduced.toReal]
    field_simp
    nlinarith only [hs,hdisc]
  have hint : IsIntegral ℚ γ.toReal := ⟨P,hmon,hzero⟩
  have hmin := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.dvd ℚ γ.toReal hzero) (hdeg.trans ((minpoly.two_le_natDegree_iff hint).mpr hx))
  unfold RealQuadratic.conj
  rw [← hmin]
  simp [P, Polynomial.coeff_X_pow]
  ring

theorem card_small_divisors_of_squarefree {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) :
    (m.divisors.filter (fun a ↦ a^2 < m)).card = 2 ^ (m.primeFactors.card - 1) := by
  have hm₀ : m ≠ 0 := by omega
  have htot : m.divisors.card = 2^m.primeFactors.card := by
    rw [Nat.card_divisors hm₀]
    calc
      _ = ∏ _p ∈ m.primeFactors, 2 := Finset.prod_congr rfl fun p hp ↦ by
        rw [Nat.factorization_eq_one_of_squarefree hsf
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
      _ = _ := by simp
  have complementary {a : ℕ} (ha : a ∈ m.divisors) :
      m/a ∈ m.divisors ∧ m/(m/a) = a ∧ (a^2 < m ↔ ¬ (m/a)^2 < m) := by
    have hd := (Nat.mem_divisors.mp ha).1
    obtain ⟨b,hb⟩ := hd
    have ha₀ : 0 < a := Nat.pos_of_ne_zero fun hz ↦ hm₀ (by rw [hb,hz,zero_mul])
    have hb₀ : 0 < b := Nat.pos_of_ne_zero fun hz ↦ hm₀ (by rw [hb,hz,mul_zero])
    have hab : a ≠ b := by
      intro hab
      have nunit := hsf a (by rw [hb,hab])
      have : a = 1 := Nat.isUnit_iff.mp nunit
      rw [← hab, this] at hb; omega
    have hdiv : m/a = b := by rw [hb, Nat.mul_div_cancel_left _ ha₀]
    rw [hdiv]
    refine ⟨Nat.mem_divisors.mpr ⟨⟨a, by rw [hb,mul_comm]⟩, hm₀⟩, ?_, ?_⟩
    · rw [hb, Nat.mul_div_cancel _ hb₀]
    · rw [hb, sq, sq, Nat.mul_lt_mul_left ha₀, mul_comm a b, Nat.mul_lt_mul_left hb₀]
      omega
  have heq : (m.divisors.filter (fun a ↦ a^2 < m)).card =
      (m.divisors.filter (fun a ↦ ¬ a^2 < m)).card := by
    apply Finset.card_bij' (fun a _ ↦ m/a) (fun b _ ↦ m/b)
    · intro a ha
      obtain ⟨ha,hlt⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(complementary ha).1,(complementary ha).2.2.mp hlt⟩
    · intro b hb
      obtain ⟨hb,hle⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨(complementary hb).1,not_not.mp (fun hn ↦ hle ((complementary hb).2.2.mpr hn))⟩
    · exact fun a ha ↦ (complementary (Finset.mem_filter.mp ha).1).2.1
    · exact fun b hb ↦ (complementary (Finset.mem_filter.mp hb).1).2.1
  have hpart := Finset.card_filter_add_card_filter_not (s := m.divisors) (p := fun a ↦ a^2 < m)
  have hp : 0 < m.primeFactors.card := by
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    exact Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpm,hm₀⟩⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [← heq,htot,hk,pow_succ] at hpart
  rw [hk,Nat.succ_sub_one]; omega

def IsTypeB1 (γ : ℝ) : Prop := IsTypeB γ ∧ Even ⌊γ⌋

/-- Unfolding of `RealQuadratic.IsTypeB1`: `γ` is of type `B1` exactly when it is of type `B`
(`Tr γ = ⌊γ⌋`) and `⌊γ⌋` is even. -/
theorem isTypeB1_def (γ : ℝ) : IsTypeB1 γ ↔ IsTypeB γ ∧ Even ⌊γ⌋ := Iff.rfl

theorem isTypeB1_iff_trace_floor (γ : ℝ) :
    IsTypeB1 γ ↔ γ + conj γ = (⌊γ⌋ : ℝ) ∧ Even ⌊γ⌋ := Iff.rfl

/-- First projection: a type-`B1` number is of type `B`, i.e. satisfies the trace condition
`γ + γ' = ⌊γ⌋`. -/
theorem IsTypeB1.isTypeB {γ : ℝ} (h : IsTypeB1 γ) : IsTypeB γ := h.1

theorem IsTypeB1.even_floor {γ : ℝ} (h : IsTypeB1 γ) : Even ⌊γ⌋ := h.2

private lemma card_typeB1_zero {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h1 : m % 4 = 1) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB1 γ.toReal} = 0 := by
  letI : IsEmpty {γ : Reduced (fieldDisc m) // IsTypeB1 γ.toReal} := ⟨fun ⟨γ,hγ⟩ ↦ by
    obtain ⟨q,hq⟩ := hγ.2
    have htr := γ.trace_toReal hm hsf
    have he := hγ.1
    change γ.toReal + conj γ.toReal = (⌊γ.toReal⌋ : ℝ) at he
    rw [htr,hq] at he
    have ha : (γ.a : ℝ) ≠ 0 := by exact_mod_cast γ.a_pos.ne'
    have hcoef : -γ.b = (q+q)*γ.a := by exact_mod_cast (div_eq_iff ha).mp he
    have hb : γ.b = -(q+q)*γ.a := by linarith
    have hd : (4 : ℤ) ∣ fieldDisc m := by
      refine ⟨q^2 * γ.a^2 - γ.a*γ.c, ?_⟩
      calc
        fieldDisc m = γ.b^2 - 4*γ.a*γ.c := γ.disc_eq.symm
        _ = _ := by rw [hb]; ring
    rw [fieldDisc, if_pos h1] at hd
    have hd' : 4 ∣ m := by exact_mod_cast hd
    omega⟩
  exact Nat.card_of_isEmpty

private lemma sqrt_fieldDisc_of_ne_one {m : ℕ} (h : m % 4 ≠ 1) :
    Real.sqrt (fieldDisc m : ℝ) = 2 * Real.sqrt (m : ℝ) := by
  rw [fieldDisc, if_neg h]; push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [show Real.sqrt (4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

private lemma typeB1_coordinates {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) (h₄ : m % 4 ≠ 1)
    (γ : Reduced (fieldDisc m)) (hγ : IsTypeB1 γ.toReal) :
    γ.a ∣ (m : ℤ) ∧ γ.a ^ 2 < (m : ℤ) ∧
      γ.b = -2 * γ.a * ⌊Real.sqrt (m : ℝ) / γ.a⌋ := by
  obtain ⟨q,hq⟩ := hγ.2
  have htr := γ.trace_toReal hm hsf
  have h := hγ.1
  change γ.toReal + RealQuadratic.conj γ.toReal = (⌊γ.toReal⌋ : ℝ) at h
  rw [htr,hq] at h
  have ha : (0 : ℝ) < γ.a := by exact_mod_cast γ.a_pos
  have he : -γ.b = (q+q)*γ.a := by exact_mod_cast (div_eq_iff ha.ne').mp h
  have hb : γ.b = -2 * γ.a * q := by linarith only [he]
  have hd : γ.b^2 - 4*γ.a*γ.c = 4*(m:ℤ) := γ.disc_eq.trans (if_neg h₄)
  rw [hb] at hd
  have hval : γ.toReal = (q : ℝ) + Real.sqrt (m : ℝ) / γ.a := by
    rw [Reduced.toReal, hb, sqrt_fieldDisc_of_ne_one h₄]; push_cast; field_simp
  have hf : ⌊Real.sqrt (m : ℝ) / γ.a⌋ = q := by
    rw [hval, Int.floor_intCast_add] at hq; omega
  have hgt : 1 < γ.toReal := by
    rw [Reduced.toReal, lt_div_iff₀ (by positivity)]; simpa using γ.reduced_upper
  have hqpos : 1 ≤ q := by
    have hh : (1:ℤ) ≤ ⌊γ.toReal⌋ := Int.le_floor.mpr (by simpa using hgt.le)
    omega
  have hle : (1:ℝ) ≤ Real.sqrt (m : ℝ) / γ.a := calc
    _ ≤ (q:ℝ) := by exact_mod_cast hqpos
    _ ≤ _ := by rw [← hf]; exact Int.floor_le _
  have ham : (γ.a : ℝ) ≤ Real.sqrt m := by simpa using (le_div_iff₀ ha).mp hle
  have hasq : γ.a^2 ≤ (m:ℤ) := by
    have := (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).mpr ham
    rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ m)] at this
    exact_mod_cast this
  refine ⟨⟨γ.a*q^2-γ.c, by nlinarith only [hd]⟩, lt_of_le_of_ne hasq ?_, by rwa [hf]⟩
  intro heq
  have ht : γ.a.natAbs ^ 2 = m := by
    exact_mod_cast (show (γ.a.natAbs : ℤ)^2 = m by simpa [Int.natAbs_of_nonneg γ.a_pos.le] using heq)
  have hu := Nat.isUnit_iff.mp (hsf γ.a.natAbs (dvd_of_eq (by simpa only [sq] using ht)))
  rw [hu] at ht; omega

private lemma exists_typeB1_with_leading_coeff {m d : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h₄ : m % 4 ≠ 1) (hd : d ∣ m) (hlt : d ^ 2 < m) :
    ∃ γ : Reduced (fieldDisc m), IsTypeB1 γ.toReal ∧ γ.a = d := by
  obtain ⟨k,hk⟩ := hd
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h ↦ by rw [h,zero_mul] at hk; omega
  have hcop := Nat.coprime_of_squarefree_mul (hk ▸ hsf)
  have ha : (0:ℝ) < d := by exact_mod_cast hdpos
  let x := Real.sqrt (m:ℝ) / d
  let q := ⌊x⌋
  have hx : 1 < x := by
    apply (lt_div_iff₀ ha).mpr; rw [one_mul]
    apply (Real.lt_sqrt ha.le).mpr
    exact_mod_cast hlt
  have hq : (1:ℤ) ≤ q := Int.le_floor.mpr (by simpa using hx.le)
  have hqle : (q : ℝ) ≤ x := Int.floor_le x
  have hxq : x < (q:ℝ)+1 := Int.lt_floor_add_one x
  have hqn : (q:ℝ) ≠ x := by
    intro he
    have hr : (q:ℝ)*(d:ℝ) = Real.sqrt m := (eq_div_iff ha.ne').mp he
    have hsq : (q*(d:ℤ))^2 = m := by
      have ht := congrArg (· ^ 2) hr
      rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ m)] at ht
      exact_mod_cast ht
    let n := (q*(d:ℤ)).natAbs
    have hn : n^2 = m := by
      apply Nat.cast_injective (R := ℤ)
      simpa only [n, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hsq
    have hu := Nat.isUnit_iff.mp (hsf n (by rw [← hn,sq]))
    rw [hu] at hn; omega
  have hs0 : (q:ℝ)*(d:ℝ) < Real.sqrt m := (lt_div_iff₀ ha).mp (lt_of_le_of_ne hqle hqn)
  have hs1 : Real.sqrt m < ((q:ℝ)+1)*d := (div_lt_iff₀ ha).mp hxq
  have hs2 : (d:ℝ) < Real.sqrt m := by simpa using (lt_div_iff₀ ha).mp hx
  have hq₀ : (0:ℝ) ≤ q := by exact_mod_cast (show (0:ℤ) ≤ q by omega)
  let γ : Reduced (fieldDisc m) := {
    a := d, b := -2*(d:ℤ)*q, c := (d:ℤ)*q^2 - k
    a_pos := by exact_mod_cast hdpos
    isPrimitive := by
      intro e hed _ hec
      apply hcop.isCoprime.isUnit_of_dvd' hed
      have he := dvd_sub (dvd_mul_of_dvd_left hed (q^2)) hec
      simpa using he
    disc_eq := by rw [fieldDisc,if_neg h₄,hk]; push_cast; ring
    reduced_lower := by rw [sqrt_fieldDisc_of_ne_one h₄]; push_cast; linarith only [hs0]
    reduced_mid := by rw [sqrt_fieldDisc_of_ne_one h₄]; push_cast; linarith only [hs1]
    reduced_upper := by
      rw [sqrt_fieldDisc_of_ne_one h₄]; push_cast
      nlinarith only [hs2, mul_nonneg hq₀ ha.le] }
  have hγ : γ.toReal = (q:ℝ)+x := by
    change (-((-2*(d:ℤ)*q : ℤ) : ℝ)+Real.sqrt (fieldDisc m : ℝ))/(2*(d:ℝ)) = _
    rw [sqrt_fieldDisc_of_ne_one h₄]; push_cast; dsimp [x]; field_simp
  have hfloor : ⌊γ.toReal⌋ = q+q := by rw [hγ, Int.floor_intCast_add]
  refine ⟨γ, ⟨?_, ⟨q,hfloor⟩⟩, rfl⟩
  change γ.toReal + RealQuadratic.conj γ.toReal = (⌊γ.toReal⌋:ℝ)
  rw [γ.trace_toReal hm hsf, hfloor]
  change -((-2*(d:ℤ)*q:ℤ):ℝ)/(d:ℝ) = _
  push_cast; field_simp; ring

private lemma bijective_typeB1_leading_coeff {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h₄ : m % 4 ≠ 1) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB1 γ.toReal} =
      (m.divisors.filter (fun a ↦ a^2 < m)).card := by
  let S := m.divisors.filter (fun a ↦ a^2 < m)
  let f (γ : {γ : Reduced (fieldDisc m) // IsTypeB1 γ.toReal}) : S := ⟨γ.1.a.natAbs, by
    have hc := typeB1_coordinates hm hsf h₄ γ.1 γ.2
    have hpos := Int.natAbs_of_nonneg γ.1.a_pos.le
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_,by omega⟩,?_⟩
    · exact_mod_cast (show (γ.1.a.natAbs : ℤ) ∣ (m:ℤ) by simpa only [hpos] using hc.1)
    · exact_mod_cast (show (γ.1.a.natAbs : ℤ)^2 < (m:ℤ) by simpa only [hpos] using hc.2.1)⟩
  suffices Function.Bijective f by
    exact (Nat.card_congr (Equiv.ofBijective f this)).trans (Nat.card_eq_finsetCard S)
  constructor
  · rintro ⟨γ,hγ⟩ ⟨δ,hδ⟩ heq
    have ha : γ.a = δ.a := by
      have hv := congrArg (fun i : S ↦ (i.val : ℤ)) heq
      change (γ.a.natAbs : ℤ) = (δ.a.natAbs : ℤ) at hv
      simpa only [Int.natAbs_of_nonneg γ.a_pos.le, Int.natAbs_of_nonneg δ.a_pos.le] using hv
    have hb := (typeB1_coordinates hm hsf h₄ γ hγ).2.2
    rw [ha, ← (typeB1_coordinates hm hsf h₄ δ hδ).2.2] at hb
    have hd := γ.disc_eq.trans δ.disc_eq.symm
    rw [ha,hb] at hd
    have hc : γ.c = δ.c := by
      have h' : (4*δ.a)*γ.c = (4*δ.a)*δ.c := by linarith only [hd]
      exact mul_left_cancel₀ (by have := δ.a_pos; positivity) h'
    apply Subtype.ext
    cases γ; cases δ; congr
  · intro a
    obtain ⟨had,hlt⟩ := Finset.mem_filter.mp a.2
    obtain ⟨γ,hγ,ha⟩ := exists_typeB1_with_leading_coeff hm hsf h₄ (Nat.mem_divisors.mp had).1 hlt
    refine ⟨⟨γ,hγ⟩, Subtype.ext ?_⟩
    change γ.a.natAbs = _
    simp [ha]

theorem card_typeB1 (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB1 γ.toReal} =
      if m % 4 = 1 then 0 else 2 ^ (m.primeFactors.card - 1) := by
  split_ifs with h
  · exact card_typeB1_zero hm hsf h
  · exact (bijective_typeB1_leading_coeff hm hsf h).trans (card_small_divisors_of_squarefree hm hsf)

theorem card_typeB1_of_mod_four_eq_one {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h1 : m % 4 = 1) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB1 γ.toReal} = 0 := card_typeB1_zero hm hsf h1

theorem card_typeB1_of_mod_four_ne_one {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h1 : m % 4 ≠ 1) :
    Nat.card {γ : Reduced (fieldDisc m) // IsTypeB1 γ.toReal} =
      2 ^ (m.primeFactors.card - 1) := by simpa [h1] using card_typeB1 m hm hsf

theorem card_typeB1_gamma (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) :
    (Gamma m ∩ {γ : ℝ | IsTypeB1 γ}).ncard =
      if m % 4 = 1 then 0 else 2 ^ (m.primeFactors.card - 1) := by
  have hi : Gamma m ∩ {γ : ℝ | IsTypeB1 γ} =
      Reduced.toReal '' {t : Reduced (fieldDisc m) | IsTypeB1 t.toReal} := by
    ext x
    constructor
    · rintro ⟨⟨t,rfl⟩,ht⟩
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,rfl⟩,ht⟩
  rw [hi,Set.ncard_image_of_injective _ (Reduced.toReal_injective hm hsf)]
  exact card_typeB1 m hm hsf

end RealQuadratic
