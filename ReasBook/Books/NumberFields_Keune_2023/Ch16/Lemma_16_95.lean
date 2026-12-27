/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Notation_16_93
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! # Lemma 16.60 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace IsPrimitiveRoot

variable {l : ℕ} [Fact l.Prime] {K : Type u} [Field K] [CharZero K] [NumberField K]
  [IsCyclotomicExtension {l} ℚ K] {ζ : K}

private noncomputable def lambdaResidue (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l) :
    (𝓞 K) ⧸ Ideal.span {hζ.lambda} ≃+* ZMod l := by
  classical
  have hI : Ideal.span {hζ.lambda} = Ideal.span {hζ.toInteger - 1} := by
    rw [show hζ.lambda = -(hζ.toInteger - 1) by unfold lambda; ring, Ideal.span_singleton_neg]
  letI : Finite (𝓞 K ⧸ Ideal.span {hζ.lambda}) :=
    hI.symm ▸ hζ.finite_quotient_toInteger_sub_one (Fact.out : l.Prime).one_lt
  letI := Fintype.ofFinite (𝓞 K ⧸ Ideal.span {hζ.lambda})
  have hcard : Fintype.card (𝓞 K ⧸ Ideal.span {hζ.lambda}) = l := by
    rw [← Nat.card_eq_fintype_card, hI, hζ.card_quotient_toInteger_sub_one,
      hζ.norm_toInteger_sub_one_of_prime_ne_two' hodd]
    simp
  exact (ZMod.ringEquivOfPrime _ Fact.out hcard).symm

private noncomputable def lambdaRed (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l) : 𝓞 K →+* ZMod l :=
  (lambdaResidue hodd hζ).toRingHom.comp (Ideal.Quotient.mk _)

private theorem lambda_dvd_iff_lambdaRed_eq_zero (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l)
    (a : 𝓞 K) : hζ.lambda ∣ a ↔ lambdaRed hodd hζ a = 0 := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change Ideal.Quotient.mk (Ideal.span {hζ.lambda}) a = 0 ↔
    lambdaResidue hodd hζ (Ideal.Quotient.mk (Ideal.span {hζ.lambda}) a) = 0
  rw [← map_zero (lambdaResidue hodd hζ), (lambdaResidue hodd hζ).injective.eq_iff]

private theorem primitive_power_mod_square (hζ : IsPrimitiveRoot ζ l) (n : ℕ) :
    hζ.lambda ^ 2 ∣ hζ.toInteger ^ n - (1 - (n : 𝓞 K) * hζ.lambda) := by
  have hη : hζ.toInteger = 1 - hζ.lambda := by unfold lambda; ring
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a * hζ.toInteger + (n : 𝓞 K), ?_⟩
    rw [pow_succ, Nat.cast_succ]
    calc
      _ = (hζ.toInteger ^ n - (1 - (n : 𝓞 K) * hζ.lambda)) * hζ.toInteger +
          (n : 𝓞 K) * hζ.lambda ^ 2 := by
            conv_lhs => rw [show hζ.toInteger ^ n * hζ.toInteger =
              hζ.toInteger ^ n * (1 - hζ.lambda) by rw [← hη]]
            conv_rhs => rw [show (hζ.toInteger ^ n - (1 - (n : 𝓞 K) * hζ.lambda)) * hζ.toInteger =
              (hζ.toInteger ^ n - (1 - (n : 𝓞 K) * hζ.lambda)) * (1 - hζ.lambda) by rw [← hη]]
            ring
      _ = _ := by rw [ha]; ring

private theorem rootsOfUnity_as_pow (hζ : IsPrimitiveRoot ζ l) (s : rootsOfUnity l (𝓞 K)) :
    ∃ k < l, ((s : (𝓞 K)ˣ) : 𝓞 K) = hζ.toInteger ^ k := by
  have hs : (s : (𝓞 K)ˣ) ^ l = 1 := s.property
  obtain ⟨k, hk, he⟩ := hζ.toInteger_isPrimitiveRoot.eq_pow_of_pow_eq_one
    (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hs)
  exact ⟨k, hk, he.symm⟩

private theorem lambdaRed_root_eq_one (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l)
    (s : rootsOfUnity l (𝓞 K)) : lambdaRed hodd hζ ((s : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
  have hlambda := (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ hζ.lambda).mp dvd_rfl
  have hζ1 : lambdaRed hodd hζ hζ.toInteger = 1 := by
    change lambdaRed hodd hζ (1 - hζ.toInteger) = 0 at hlambda
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at hlambda
  obtain ⟨k, _, hk⟩ := rootsOfUnity_as_pow hζ s
  rw [hk, map_pow, hζ1, one_pow]

private theorem roots_eq_of_mul_congr (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l)
    {a : 𝓞 K} (ha : ¬ hζ.lambda ∣ a) {p q : rootsOfUnity l (𝓞 K)}
    (h : hζ.lambda ^ 2 ∣ ((p : (𝓞 K)ˣ) : 𝓞 K) * a - ((q : (𝓞 K)ˣ) : 𝓞 K) * a) : p = q := by
  have hlambda : hζ.lambda ≠ 0 := by
    intro h
    change 1 - hζ.toInteger = 0 at h
    have h' := (sub_eq_zero.mp h).symm
    exact hζ.ne_one (Fact.out : l.Prime).one_lt (congrArg (fun z : 𝓞 K ↦ (z : K)) h')
  obtain ⟨k, hklt, hk⟩ := rootsOfUnity_as_pow hζ p
  obtain ⟨j, hjlt, hj⟩ := rootsOfUnity_as_pow hζ q
  obtain ⟨u, hu⟩ := primitive_power_mod_square hζ k
  obtain ⟨v, hv⟩ := primitive_power_mod_square hζ j
  obtain ⟨z, hz⟩ := h
  rw [hk, hj] at hz
  have hc : hζ.lambda ∣ ((j : 𝓞 K) - k) * a := by
    refine ⟨z - (u - v) * a, mul_left_cancel₀ hlambda ?_⟩
    linear_combination hz - a * hu + a * hv
  have hc' := (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ _).mp hc
  simp only [map_mul, map_sub, map_natCast] at hc'
  have h := (mul_eq_zero.mp hc').resolve_right (mt (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ a).mpr ha)
  have hjk : j = k := by
    have he := congrArg ZMod.val (sub_eq_zero.mp h)
    simpa only [ZMod.val_natCast_of_lt hjlt, ZMod.val_natCast_of_lt hklt] using he
  apply Subtype.ext
  apply Units.ext
  rw [hk, hj, hjk]

theorem existsUnique_factorization_mod_lambda_sq (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l)
    (α : 𝓞 K) (hα : ¬ hζ.lambda ∣ α) :
    ∃! p : rootsOfUnity l (𝓞 K) × (ZMod l)ˣ,
      hζ.lambda ^ 2 ∣ ((p.1 : (𝓞 K)ˣ) : 𝓞 K) * α - (((p.2 : ZMod l).val : ℕ) : 𝓞 K) := by
  classical
  let ρ := lambdaRed hodd hζ
  let a := ρ α
  have ha : a ≠ 0 := mt (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ α).mpr hα
  let e := Units.mk0 a ha
  have hae : ρ ((a.val : ℕ) : 𝓞 K) = a := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨y, hy⟩ : hζ.lambda ∣ α - (a.val : 𝓞 K) := by
    apply (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ _).mpr
    change ρ (α - (a.val : 𝓞 K)) = 0
    rw [map_sub, hae]; exact sub_self a
  let k := ρ y / a
  have hka : ρ ((k.val : ℕ) : 𝓞 K) = k := by rw [map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨z, hz⟩ : hζ.lambda ∣ y - (k.val : 𝓞 K) * (a.val : 𝓞 K) := by
    apply (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ _).mpr
    change ρ (y - (k.val : 𝓞 K) * (a.val : 𝓞 K)) = 0
    rw [map_sub, map_mul, hka, hae, div_mul_cancel₀ _ ha, sub_self]
  let r := (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne l)).unit
  let u : rootsOfUnity l (𝓞 K) :=
    ⟨r ^ k.val, by
      change (r ^ k.val) ^ l = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      have hr : r ^ l = 1 := Units.ext hζ.toInteger_isPrimitiveRoot.pow_eq_one
      rw [hr, one_pow]⟩
  have hu' : ((u : (𝓞 K)ˣ) : 𝓞 K) = hζ.toInteger ^ k.val := rfl
  obtain ⟨w, hw⟩ := primitive_power_mod_square hζ k.val
  have hu : hζ.lambda ^ 2 ∣ ((u : (𝓞 K)ˣ) : 𝓞 K) * α - (a.val : 𝓞 K) := by
    refine ⟨z - (k.val : 𝓞 K) * y + w * α, ?_⟩
    rw [hu']
    linear_combination hy + hζ.lambda * hz - (k.val : 𝓞 K) * hζ.lambda * hy + α * hw
  refine ⟨(u,e), hu, ?_⟩
  intro p hp
  have hp' := (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ _).mp
    ((dvd_pow dvd_rfl (by decide : 2 ≠ 0)).trans hp)
  simp only [map_sub, map_mul, lambdaRed_root_eq_one, one_mul, map_natCast, ZMod.natCast_zmod_val] at hp'
  have he : p.2 = e := Units.ext (sub_eq_zero.mp hp').symm
  have hp'' : hζ.lambda ^ 2 ∣ ((p.1 : (𝓞 K)ˣ) : 𝓞 K) * α - (a.val : 𝓞 K) := by
    rw [he] at hp
    exact hp
  have hd := dvd_sub hp'' hu
  rw [sub_sub_sub_cancel_right] at hd
  exact Prod.ext (roots_eq_of_mul_congr hodd hζ hα hd) he

theorem mul_congr_mod_lambda_sq_iff (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l)
    (p q : rootsOfUnity l (𝓞 K) × (ZMod l)ˣ) :
    hζ.lambda ^ 2 ∣ ((p.1 : (𝓞 K)ˣ) : 𝓞 K) * (((p.2 : ZMod l).val : ℕ) : 𝓞 K) -
        ((q.1 : (𝓞 K)ˣ) : 𝓞 K) * (((q.2 : ZMod l).val : ℕ) : 𝓞 K) ↔ p = q := by
  constructor
  · intro h
    have h' := (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ _).mp
      ((dvd_pow dvd_rfl (by decide : 2 ≠ 0)).trans h)
    simp only [map_sub, map_mul, lambdaRed_root_eq_one, one_mul, map_natCast,
      ZMod.natCast_zmod_val] at h'
    have he : p.2 = q.2 := Units.ext (sub_eq_zero.mp h')
    rw [he] at h
    have hb : ¬ hζ.lambda ∣ (((q.2 : ZMod l).val : ℕ) : 𝓞 K) := by
      rw [lambda_dvd_iff_lambdaRed_eq_zero hodd hζ, map_natCast, ZMod.natCast_zmod_val]
      exact q.2.ne_zero
    exact Prod.ext (roots_eq_of_mul_congr hodd hζ hb h) he
  · rintro rfl
    rw [sub_self]
    exact dvd_zero _

end IsPrimitiveRoot
