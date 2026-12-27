/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Lemma_15_24
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Corollary 15.16 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField WithZero nonZeroDivisors
open Polynomial IsDedekindDomain
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace NumberField

universe u v

/-- The different contains the derivative of every polynomial vanishing at an
integral primitive element. A prime not containing such a derivative is unramified. -/
theorem unramified_at_of_primitive_derivative {A B K L : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsFractionRing A K] [IsFractionRing B L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [Module.IsTorsionFree A B]
    [Module.Finite A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    (x : B) (hx : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (f : A[X]) (hf : aeval x f = 0) (q : Ideal B) [q.IsPrime]
    (hder : aeval x (derivative f) ∉ q) : Algebra.IsUnramifiedAt A q := by
  have h := aeval_derivative_mem_differentIdeal A K L x hx
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegralClosure.isIntegral A L x) hf
  have hm : aeval x (derivative (minpoly A x * g)) ∈ differentIdeal A B := by
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  apply (not_dvd_differentIdeal_iff (A := A) (B := B)).mp
  intro hd
  exact hder ((Ideal.dvd_iff_le.mp hd) hm)

private theorem integral_denominator_prime {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (a : K) (ha : p.valuation K a = 1) :
    ∃ r d : 𝓞 K, r ∉ p.asIdeal ∧ d ∉ p.asIdeal ∧ (r : K) = a * (d : K) := by
  let A := p.valuationSubringAtPrime K
  have ham : a ∈ A := by
    rw [show A = (p.valuation K).valuationSubring from p.valuationSubringAtPrime_eq_valuationSubring]
    exact ha.le
  let t : A := ⟨a,ham⟩
  obtain ⟨r,d,hd⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl t
  have he := congrArg (fun x : A => (x : K)) (IsLocalization.mk'_spec A r d)
  rw [hd] at he
  change a * ((d : 𝓞 K) : K) = (r : K) at he
  have hdn : (d : 𝓞 K) ∉ p.asIdeal := d.2
  have hrn : r ∉ p.asIdeal := (p.valuation_eq_one_iff_notMem (K := K)).mp (by
    change p.valuation K (r : K) = 1
    rw [← he,map_mul,ha,one_mul]
    exact (p.valuation_eq_one_iff_notMem (K := K)).mpr hdn)
  exact ⟨r,d,hrn,hdn,he.symm⟩

/-- A prime at which both the radicand and the exponent are units is
unramified in the radical extension. -/
theorem isUnramifiedIn_adjoin_nthRoot_unit {K : Type u} {L : Type v}
    [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {n : ℕ} (hζ : (primitiveRoots n K).Nonempty) (a : Kˣ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (ha : p.valuation K (a : K) = 1) (hn : p.valuation K (n : K) = 1)
    (b : L) (hb : b ^ n = algebraMap K L (a : K))
    (hgen : IntermediateField.adjoin K {b} = ⊤) :
    Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := by
  classical
  have hnz : n ≠ 0 := by intro h; subst n; simp at hn
  have hnpos : 0 < n := Nat.pos_of_ne_zero hnz
  obtain ⟨r,d,hr,hd,he⟩ := integral_denominator_prime p (a : K) ha
  let x := b * algebraMap K L (d : K)
  let c : 𝓞 K := r * d ^ (n-1)
  have hdK : (d : K) ≠ 0 := by
    intro h; apply hd; have : d = 0 := (RingOfIntegers.coe_eq_zero_iff).mp h
    simp [this]
  have hxpow : x ^ n = algebraMap K L (c : K) := by
    dsimp [x,c]
    rw [mul_pow,hb,← map_pow,← map_mul]
    congr 1
    push_cast
    change (a : K) * (d : K) ^ n = (r : K) * (d : K) ^ (n-1)
    rw [he,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hxint : IsIntegral (𝓞 K) x := by
    refine ⟨X ^ n - C c, Polynomial.monic_X_pow_sub_C _ hnz, ?_⟩
    simp [hxpow, ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
  have hxintZ : IsIntegral ℤ x := isIntegral_trans x hxint
  let X' : 𝓞 L := ⟨x,hxintZ⟩
  have hX' : algebraMap (𝓞 L) L X' = x := rfl
  have hgenx : Algebra.adjoin K {algebraMap (𝓞 L) L X'} = ⊤ := by
    rw [hX']
    have hbgen : Algebra.adjoin K {b} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K b), hgen]
      rfl
    apply top_unique
    rw [← hbgen, Algebra.adjoin_le_iff]
    intro z hz
    have hz' : z = b := Set.mem_singleton_iff.mp hz
    subst z
    have heq : b = algebraMap K L ((d : K)⁻¹) * x := by
      rw [map_inv₀]; dsimp [x]
      have hdL : algebraMap K L (d : K) ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).2 hdK
      rw [← mul_assoc, mul_comm ((algebraMap K L) (d : K))⁻¹ b, mul_assoc, inv_mul_cancel₀ hdL, mul_one]
    rw [heq]
    exact (Algebra.adjoin K {x}).mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (Set.mem_singleton _))
  have hXpow : X' ^ n = algebraMap (𝓞 K) (𝓞 L) c := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow, hX', ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L]
    exact hxpow
  intro q hq hqp
  letI : q.IsPrime := hq
  letI : q.LiesOver p.asIdeal := hqp
  refine unramified_at_of_primitive_derivative (K := K) (L := L) X' hgenx (X ^ n - C c) ?_ q ?_
  · simp [hXpow]
  · rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    simp only [map_mul, aeval_X, map_pow, map_natCast]
    intro h
    rcases hq.mem_or_mem h with h | h
    · apply (p.valuation_eq_one_iff_notMem (K := K) (r := (n : 𝓞 K))).mp (by simpa using hn)
      have hqover : q.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal := (Ideal.LiesOver.over (P := q) (p := p.asIdeal)).symm
      rw [← hqover]
      simpa using h
    · have hXmem : X' ∈ q := hq.mem_of_pow_mem _ h
      have hCmem : algebraMap (𝓞 K) (𝓞 L) c ∈ q := hXpow ▸ q.pow_mem_of_mem hXmem n hnpos
      have hqover : q.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal := (Ideal.LiesOver.over (P := q) (p := p.asIdeal)).symm
      have hc : c ∈ p.asIdeal := by rwa [← hqover]
      dsimp [c] at hc
      rcases p.isPrime.mem_or_mem hc with hr' | hd'
      · exact hr hr'
      · exact hd (p.isPrime.mem_of_pow_mem _ hd')

end NumberField
