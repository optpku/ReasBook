/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Lemma_1_99
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Tactic
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations

@[expose] public noncomputable section

namespace NumberField.Quadratic
open scoped Pointwise NumberField nonZeroDivisors
open Polynomial

set_option maxHeartbeats 1800000 in
lemma int_of_quadratic {K : Type*} [Field K] [NumberField K] (x : K) (a b c : ℤ)
    (hxx : x * x = -(b : K) * x - (a : K) * c) :
    IsIntegral ℤ x := by
  refine ⟨(X - C (-b)) * X + C (a * c), ?_, ?_⟩
  · have hd : degree (C (a * c)) <
        degree ((X - C (-b)) * X) := by
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_mul, degree_X_sub_C, degree_X]
      decide
    exact ((monic_X_sub_C (-b)).mul monic_X).add_of_left hd
  · change Polynomial.eval₂ (algebraMap ℤ K) x
        ((X - C (-b)) * X + C (a * c)) = 0
    simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
    rw [map_neg, map_mul]
    change (x - -(b : K)) * x + (a : K) * (c : K) = 0
    rw [sub_mul, hxx]
    ring

section
open scoped NumberField

set_option maxHeartbeats 1800000 in
lemma orderdisc {K : Type*} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (ι : K →+* ℂ) (x : K)
    (hint : IsIntegral ℤ x)
    (hx : (minpoly ℚ (ι x)).natDegree = 2) :
    Submodule.span ℤ ({1, x} : Set K) = (integralClosure ℤ K).toSubmodule ↔
      Algebra.discr ℚ ![(1 : K), x] = (NumberField.discr K : ℚ) := by
  -- The degree hypothesis excludes rational elements.
  have hnotrat : ∀ q : ℚ, algebraMap ℚ K q ≠ x := by
    intro q hq
    have hdeg : (minpoly ℚ (ι x)).natDegree = 1 := by
      apply minpoly.natDegree_eq_one_iff.mpr
      refine ⟨q, ?_⟩
      rw [← hq]
      simp
    omega
  -- Linear independence of (1, x) over ℚ.
  let w : Fin 2 → K := ![1, x]
  have hli : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have he : algebraMap ℚ K (g 0) + algebraMap ℚ K (g 1) * x = 0 := by
      simpa [Fin.sum_univ_two, w, Algebra.smul_def] using hg
    have h1 : g 1 = 0 := by
      by_contra hn
      have hn' : algebraMap ℚ K (g 1) ≠ 0 := by
        exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap ℚ K).injective (mem_nonZeroDivisors_of_ne_zero hn)
      apply hnotrat (-(g 0) / g 1)
      rw [map_div₀, map_neg, div_eq_iff hn']
      linear_combination -he
    have h0 : g 0 = 0 := by
      have hz : algebraMap ℚ K (g 0) = 0 := by
        simpa [h1] using he
      exact (algebraMap ℚ K).injective (by simpa using hz)
    intro i
    fin_cases i
    · exact h0
    · exact h1
  -- A linearly independent pair is a basis in a quadratic extension.
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ K := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two ℚ K]
    simp
  let b : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbcoe : (⇑b : Fin 2 → K) = ![1, x] := by
    simp [b, basisOfLinearIndependentOfCardEqFinrank, w]
  have hb : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    rw [hbcoe]
    fin_cases i
    · simpa using (isIntegral_one : IsIntegral ℤ (1 : K))
    · simpa using hint
  -- Regard the basis vectors as elements of the ring of integers.
  let v : Fin 2 → 𝓞 K := fun i ↦ ⟨b i, hb i⟩
  let P : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range v)
  let n : ℕ := P.toAddSubgroup.index
  -- Transport the span along the inclusion 𝓞 K → K.
  let f : (𝓞 K) →ₗ[ℤ] K :=
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
  have hf : Function.Injective f := by
    intro a c hac
    exact Subtype.ext hac
  have hfv : f ∘ v = (⇑b : Fin 2 → K) := by
    funext i
    rfl
  have hrange : Set.range (f ∘ v) = ({1, x} : Set K) := by
    rw [hfv, hbcoe]
    ext y
    simp [eq_comm, or_comm]
  have hmap : Submodule.map f P = Submodule.span ℤ ({1, x} : Set K) := by
    change Submodule.map f (Submodule.span ℤ (Set.range v)) = _
    rw [Submodule.map_span, ← Set.range_comp, hrange]
  have htop : Submodule.map f ⊤ = (integralClosure ℤ K).toSubmodule := by
    ext y
    constructor
    · rintro ⟨a, _, rfl⟩
      exact a.property
    · intro hy
      exact ⟨⟨y, hy⟩, Submodule.mem_top, rfl⟩
  have hspan :
      Submodule.span ℤ ({1, x} : Set K) = (integralClosure ℤ K).toSubmodule ↔
        P = ⊤ := by
    rw [← hmap, ← htop]
    exact (Submodule.map_injective_of_injective hf).eq_iff
  -- An additive subgroup has index one precisely when it is the whole group.
  have hindex : P = ⊤ ↔ n = 1 := by
    change P = ⊤ ↔ P.toAddSubgroup.index = 1
    rw [AddSubgroup.index_eq_one]
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      apply top_unique
      intro y _
      change y ∈ P.toAddSubgroup
      rw [h]
      exact AddSubgroup.mem_top y
  -- Combine the two supplied discriminant comparison theorems.
  have hd : Algebra.discr ℚ ![(1 : K), x] =
      (((n : ℤ) ^ 2 * NumberField.discr K : ℤ) : ℚ) := by
    rw [← hbcoe, ← NumberField.coe_discr_of_isIntegral b hb,
      NumberField.discr_eq_index_sq_mul_discr b hb]
    rfl
  rw [hspan, hindex, hd]
  -- Cancel the nonzero field discriminant and use nonnegativity of the index.
  constructor
  · intro hn
    simp [hn]
  · intro he
    have he' : (n : ℤ) ^ 2 * NumberField.discr K = NumberField.discr K := by
      exact_mod_cast he
    have hD : NumberField.discr K ≠ 0 := by
      apply NumberField.discr_ne_zero
    have hs : (n : ℤ) ^ 2 = 1 := by
      apply mul_right_cancel₀ hD
      simpa using he'
    have hfac : ((n : ℤ) - 1) * ((n : ℤ) + 1) = 0 := by
      nlinarith [hs]
    have hnpos : (n : ℤ) + 1 ≠ 0 := by omega
    have hn : (n : ℤ) - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hnpos
    omega
end

section
open scoped NumberField nonZeroDivisors Pointwise

section

variable {K : Type*} [Field K] [NumberField K]

/-- Membership in the scaled two-generator ℤ-submodule. -/
lemma scale_frac_span_mem (x c y : K) :
    y ∈ Submodule.span ℤ ({c, c * x} : Set K) ↔
      ∃ z ∈ Submodule.span ℤ ({(1 : K), x} : Set K), c * z = y := by
  let f : K →ₗ[ℤ] K := LinearMap.mulLeft ℤ c
  have hmap :
      Submodule.map f (Submodule.span ℤ ({(1 : K), x} : Set K)) =
        Submodule.span ℤ ({c, c * x} : Set K) := by
    rw [Submodule.map_span]
    simp [f, Set.image_insert_eq]
  rw [← hmap, Submodule.mem_map]
  rfl

set_option maxHeartbeats 1800000 in
/-- Scaling an underlying fractional-ideal lattice preserves stability
under multiplication by elements of the ring of integers. -/
lemma scale_frac_stable (x c : K)
    (I : FractionalIdeal (𝓞 K)⁰ K)
    (hI : (I : Submodule (𝓞 K) K).restrictScalars ℤ =
      Submodule.span ℤ ({(1 : K), x} : Set K))
    (r : 𝓞 K) (y : K)
    (hy : y ∈ Submodule.span ℤ ({c, c * x} : Set K)) :
    r • y ∈ Submodule.span ℤ ({c, c * x} : Set K) := by
  obtain ⟨z, hz, rfl⟩ := (scale_frac_span_mem x c y).mp hy
  refine (scale_frac_span_mem x c _).mpr ⟨r • z, ?_, ?_⟩
  · rw [← hI] at hz ⊢
    exact (I : Submodule (𝓞 K) K).smul_mem r hz
  · simp only [Algebra.smul_def]
    ring

set_option maxHeartbeats 1800000 in
/-- Both generators of the scaled lattice are integral, so the whole
ℤ-span lies in the image of the ring of integers. -/
lemma scale_frac_integral_span (x : K) (a : ℤ)
    (hint : IsIntegral ℤ ((a : K) * x)) :
    Submodule.span ℤ ({(a : K), (a : K) * x} : Set K) ≤
      (LinearMap.range
        (Algebra.ofId (𝓞 K) K).toLinearMap).restrictScalars ℤ := by
  refine Submodule.span_le.mpr ?_
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · refine ⟨(a : 𝓞 K), ?_⟩
    change algebraMap (𝓞 K) K (a : 𝓞 K) = (a : K)
    exact map_intCast (algebraMap (𝓞 K) K) a
  · exact ⟨⟨(a : K) * x, hint⟩, rfl⟩

set_option maxHeartbeats 1800000 in
/-- A stable ℤ-submodule contained in the ring of integers is the
image of an ideal of the ring of integers. -/
lemma scale_frac_preimage (T : Submodule ℤ K)
    (hstable : ∀ (r : 𝓞 K) (y : K), y ∈ T → r • y ∈ T)
    (hrange : T ≤ (LinearMap.range
      (Algebra.ofId (𝓞 K) K).toLinearMap).restrictScalars ℤ) :
    ∃ J : Ideal (𝓞 K), T =
      (Submodule.map (Algebra.ofId (𝓞 K) K).toLinearMap
        (J : Submodule (𝓞 K) (𝓞 K))).restrictScalars ℤ := by
  let f : (𝓞 K) →ₗ[𝓞 K] K :=
    (Algebra.ofId (𝓞 K) K).toLinearMap
  let U : Submodule (𝓞 K) K :=
    { carrier := {y | y ∈ T}
      zero_mem' := T.zero_mem
      add_mem' := fun hy hz => T.add_mem hy hz
      smul_mem' := fun r y hy => hstable r y hy }
  let J : Ideal (𝓞 K) := Submodule.comap f U
  refine ⟨J, ?_⟩
  ext y
  change y ∈ T ↔ y ∈ Submodule.map f (Submodule.comap f U)
  rw [Submodule.mem_map]
  constructor
  · intro hy
    have hry : y ∈ LinearMap.range f := hrange hy
    obtain ⟨z, hz⟩ := hry
    refine ⟨z, ?_, hz⟩
    change f z ∈ T
    rwa [hz]
  · rintro ⟨z, hz, rfl⟩
    exact hz

/-- Membership in the fractional ideal associated to an integral ideal
agrees with membership in its image in the number field. -/
lemma scale_frac_coeIdeal_mem (J : Ideal (𝓞 K)) (y : K) :
    y ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ↔
      y ∈ (Submodule.map (Algebra.ofId (𝓞 K) K).toLinearMap
        (J : Submodule (𝓞 K) (𝓞 K))).restrictScalars ℤ := by
  rw [FractionalIdeal.mem_coeIdeal]
  rfl

set_option maxHeartbeats 1800000 in
lemma scale_frac {K : Type*} [Field K] [NumberField K]
    (x : K) (a : ℤ) (ha : 0 < a)
    (hint : IsIntegral ℤ ((a : K) * x)) :
    (∃ I : FractionalIdeal (𝓞 K)⁰ K,
      (I : Submodule (𝓞 K) K).restrictScalars ℤ =
        Submodule.span ℤ ({(1 : K), x} : Set K)) ↔
    (∃ J : Ideal (𝓞 K),
      Submodule.span ℤ ({(a : K), (a : K) * x} : Set K) =
        (Submodule.map (Algebra.ofId (𝓞 K) K).toLinearMap
          (J : Submodule (𝓞 K) (𝓞 K))).restrictScalars ℤ) := by
  have haK : (a : K) ≠ 0 := by
    exact_mod_cast ha.ne'
  constructor
  · rintro ⟨I, hI⟩
    apply scale_frac_preimage
    · exact scale_frac_stable x (a : K) I hI
    · exact scale_frac_integral_span x a hint
  · rintro ⟨J, hJ⟩
    let I : FractionalIdeal (𝓞 K)⁰ K :=
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)⁻¹ *
        (J : FractionalIdeal (𝓞 K)⁰ K)
    have hmem (y : K) :
        y ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ↔
          y ∈ Submodule.span ℤ ({(a : K), (a : K) * x} : Set K) := by
      rw [hJ]
      exact scale_frac_coeIdeal_mem J y
    refine ⟨I, ?_⟩
    ext y
    change y ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)⁻¹ *
        (J : FractionalIdeal (𝓞 K)⁰ K) ↔
      y ∈ Submodule.span ℤ ({(1 : K), x} : Set K)
    rw [FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ :=
        (scale_frac_span_mem x (a : K) z).mp ((hmem z).mp hz)
      simpa only [← mul_assoc, inv_mul_cancel₀ haK, one_mul] using hw
    · intro hy
      refine ⟨(a : K) * y, ?_, ?_⟩
      · exact (hmem _).mpr
          ((scale_frac_span_mem x (a : K) _).mpr ⟨y, hy, rfl⟩)
      · simp only [← mul_assoc, inv_mul_cancel₀ haK, one_mul]

end
end

section
open Polynomial

namespace PrimitiveQuadratic

set_option maxHeartbeats 1800000 in
/-- A monic quadratic polynomial is determined by its two lower coefficients. -/
lemma monic_quadratic_eq (p : ℚ[X]) (hp : p.Monic)
    (hd : p.natDegree = 2) :
    p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  have h₂ : p.coeff 2 = 1 := by
    have h : p.coeff p.natDegree = 1 := hp
    rwa [hd] at h
  ext n
  by_cases hn : 2 < n
  · have hz : p.coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hn₀ : n ≠ 0 := by omega
    have hn₁ : n ≠ 1 := by omega
    have hn₂ : n ≠ 2 := by omega
    simp [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      hz, hn₀, hn₂, Ne.symm hn₁]
  · interval_cases n <;>
      simp [coeff_add, coeff_X_pow, coeff_X, coeff_C, h₂]

set_option maxHeartbeats 1800000 in
/-- Extract a monic quadratic equation over the rationals from the minimal
polynomial of a complex number of degree two. -/
lemma rational_quadratic_exists {x : ℂ}
    (hx : (minpoly ℚ x).natDegree = 2) :
    ∃ b c : ℚ, x ^ 2 + (b : ℂ) * x + (c : ℂ) = 0 := by
  have hi : IsIntegral ℚ x := by
    by_contra hni
    rw [minpoly.eq_zero hni] at hx
    simp at hx
  have hm : (minpoly ℚ x).Monic := minpoly.monic hi
  have heq := monic_quadratic_eq (minpoly ℚ x) hm hx
  refine ⟨(minpoly ℚ x).coeff 1, (minpoly ℚ x).coeff 0, ?_⟩
  have hr := minpoly.aeval ℚ x
  rw [heq] at hr
  simpa using hr

/-- Multiplication by the denominator recovers the numerator after casting
from the rationals to the complex numbers. -/
lemma rat_cast_mul_den (q : ℚ) :
    (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
  have hd : (q.den : ℂ) ≠ 0 := by
    exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def, div_mul_cancel₀ _ hd]

set_option maxHeartbeats 1800000 in
/-- Clear denominators using the product of the two positive denominators. -/
lemma integer_quadratic_exists {x : ℂ} (b c : ℚ)
    (h : x ^ 2 + (b : ℂ) * x + (c : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧
      (a : ℂ) * x ^ 2 + (b : ℂ) * x + (c : ℂ) = 0 := by
  refine ⟨(b.den : ℤ) * (c.den : ℤ),
    b.num * (c.den : ℤ), c.num * (b.den : ℤ), ?_, ?_⟩
  · have hb : (0 : ℤ) < (b.den : ℤ) := by
      exact_mod_cast b.den_pos
    have hc : (0 : ℤ) < (c.den : ℤ) := by
      exact_mod_cast c.den_pos
    exact mul_pos hb hc
  · push_cast
    rw [← rat_cast_mul_den b, ← rat_cast_mul_den c]
    linear_combination (b.den : ℂ) * (c.den : ℂ) * h

set_option maxHeartbeats 1800000 in
/-- A nonunit common divisor of a triple with positive leading coefficient
can be replaced by a positive common divisor strictly greater than one. -/
lemma positive_common_divisor {a b c d : ℤ} (ha : 0 < a)
    (hda : d ∣ a) (hdb : d ∣ b) (hdc : d ∣ c)
    (hnu : ¬ IsUnit d) :
    ∃ e : ℤ, 1 < e ∧ e ∣ a ∧ e ∣ b ∧ e ∣ c := by
  have hd₀ : d ≠ 0 := by
    intro hd
    subst d
    simp at hda
    omega
  have hd₁ : d ≠ 1 := by
    intro hd
    subst d
    exact hnu (by simp)
  have hdneg : d ≠ -1 := by
    intro hd
    subst d
    exact hnu (by simp)
  by_cases hd : 0 < d
  · exact ⟨d, by omega, hda, hdb, hdc⟩
  · refine ⟨-d, by omega, ?_, ?_, ?_⟩
    · simpa using hda
    · simpa using hdb
    · simpa using hdc

set_option maxHeartbeats 1800000 in
/-- Divide an integer quadratic equation by a nonzero common factor. -/
lemma cancel_quadratic_factor {x : ℂ} {e u v w : ℤ}
    (he : e ≠ 0)
    (h : ((e * u : ℤ) : ℂ) * x ^ 2 +
      ((e * v : ℤ) : ℂ) * x + ((e * w : ℤ) : ℂ) = 0) :
    (u : ℂ) * x ^ 2 + (v : ℂ) * x + (w : ℂ) = 0 := by
  have he' : (e : ℂ) ≠ 0 := by
    exact_mod_cast he
  push_cast at h
  apply mul_left_cancel₀ he'
  rw [mul_zero]
  linear_combination h

set_option maxHeartbeats 1800000 in
/-- Among all positive-leading-coefficient integer quadratic equations for
`x`, choose one whose leading coefficient has minimal natural absolute
value. Such an equation is primitive. -/
lemma primitive_of_integer_quadratic {x : ℂ}
    (hex : ∃ a b c : ℤ, 0 < a ∧
      (a : ℂ) * x ^ 2 + (b : ℂ) * x + (c : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧
      (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) ∧
      (a : ℂ) * x ^ 2 + (b : ℂ) * x + (c : ℂ) = 0 := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ a b c : ℤ, 0 < a ∧ a.natAbs = n ∧
      (a : ℂ) * x ^ 2 + (b : ℂ) * x + (c : ℂ) = 0
  have hP : ∃ n : ℕ, P n := by
    obtain ⟨a, b, c, ha, h⟩ := hex
    exact ⟨a.natAbs, a, b, c, ha, rfl, h⟩
  obtain ⟨a, b, c, ha, han, h⟩ := Nat.find_spec hP
  refine ⟨a, b, c, ha, ?_, h⟩
  intro d hda hdb hdc
  by_contra hnu
  obtain ⟨e, he, hea, heb, hec⟩ :=
    positive_common_divisor ha hda hdb hdc hnu
  obtain ⟨u, hu⟩ := hea
  obtain ⟨v, hv⟩ := heb
  obtain ⟨w, hw⟩ := hec
  have he₀ : e ≠ 0 := by omega
  have hu₀ : 0 < u := by
    have heu : 0 < e * u := by omega
    exact pos_of_mul_pos_right heu (by omega)
  have hua : u < a := by
    rw [hu]
    nlinarith
  have hsmall : u.natAbs < a.natAbs := by omega
  have hnew : (u : ℂ) * x ^ 2 + (v : ℂ) * x + (w : ℂ) = 0 := by
    rw [hu, hv, hw] at h
    exact cancel_quadratic_factor he₀ h
  have hPu : P u.natAbs := ⟨u, v, w, hu₀, rfl, hnew⟩
  have hmin : Nat.find hP ≤ u.natAbs := Nat.find_min' hP hPu
  omega

end PrimitiveQuadratic

/-- Every complex number of degree two over the rationals satisfies a
primitive integer quadratic equation with positive leading coefficient. -/
lemma primitive_exists {x : ℂ} (hx : (minpoly ℚ x).natDegree = 2) :
    ∃ a b c : ℤ, 0 < a ∧
      (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) ∧
      (a : ℂ) * x ^ 2 + (b : ℂ) * x + (c : ℂ) = 0 := by
  obtain ⟨b, c, h⟩ := PrimitiveQuadratic.rational_quadratic_exists hx
  exact PrimitiveQuadratic.primitive_of_integer_quadratic
    (PrimitiveQuadratic.integer_quadratic_exists b c h)
end

end NumberField.Quadratic
