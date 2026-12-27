/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Notation_16_93
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Lemma 16.63 · Keune, *Number Fields* -/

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

private def lambdaDigits (x : 𝓞 K) {m : ℕ} (a : Fin m → ZMod l) : 𝓞 K :=
  ∏ i, (1 - x ^ (i.1 + 2)) ^ (a i).val

private theorem lambdaDigits_snoc (x : 𝓞 K) {m : ℕ} (a : Fin m → ZMod l) (b : ZMod l) :
    lambdaDigits x (Fin.snoc a b) = lambdaDigits x a * (1 - x ^ (m + 2)) ^ b.val := by
  dsimp only [lambdaDigits]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

private theorem lambdaDigits_init (x : 𝓞 K) {m : ℕ} (a : Fin (m + 1) → ZMod l) :
    lambdaDigits x a = lambdaDigits x (Fin.init a) * (1 - x ^ (m + 2)) ^ (a (Fin.last m)).val := by
  conv_lhs => rw [← Fin.snoc_init_self a, lambdaDigits_snoc]

private theorem digit_linear_mod (x : 𝓞 K) (m n : ℕ) :
    x ^ (m + 3) ∣ (1 - x ^ (m + 2)) ^ n - (1 - (n : 𝓞 K) * x ^ (m + 2)) := by
  let c := x ^ (m + 2)
  have hd (k : ℕ) : c ^ 2 ∣ (1 - c) ^ k - (1 - (k : 𝓞 K) * c) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨(1 - c) * a + (k : 𝓞 K), ?_⟩
      rw [pow_succ, Nat.cast_succ]
      linear_combination (1 - c) * ha
  refine (pow_dvd_pow x (show m + 3 ≤ (m + 2) * 2 by omega)).trans ?_
  rw [pow_mul]
  exact hd n

private theorem lambdaDigits_red (ρ : 𝓞 K →+* ZMod l) {x : 𝓞 K} (hx : ρ x = 0)
    {m : ℕ} (a : Fin m → ZMod l) : ρ (lambdaDigits x a) = 1 := by
  simp only [lambdaDigits, map_prod, map_pow, map_sub, map_one, hx, zero_pow (by omega : _ + 2 ≠ 0),
    sub_zero, one_pow, Finset.prod_const_one]

private theorem lambdaDigits_init_congr (x : 𝓞 K) {m : ℕ} (a : Fin (m + 1) → ZMod l) :
    x ^ (m + 2) ∣ lambdaDigits x a - lambdaDigits x (Fin.init a) := by
  rw [lambdaDigits_init]
  let b := (a (Fin.last m)).val
  obtain ⟨z, hz⟩ := digit_linear_mod x m b
  refine ⟨lambdaDigits x (Fin.init a) * (x * z - (b : 𝓞 K)), ?_⟩
  rw [show x ^ (m + 3) = x ^ (m + 2) * x from pow_succ _ _] at hz
  linear_combination lambdaDigits x (Fin.init a) * hz

private theorem lambdaDigits_exists
    (ρ : 𝓞 K →+* ZMod l) (x : 𝓞 K) (hker : ∀ a, x ∣ a ↔ ρ a = 0)
    (α : 𝓞 K) (hα : x ^ 2 ∣ α - 1) (m : ℕ) :
    ∃ a : Fin m → ZMod l, x ^ (m + 2) ∣ α - lambdaDigits x a := by
  have hx : ρ x = 0 := (hker _).mp dvd_rfl
  induction m with
  | zero =>
      exact ⟨0, by simpa [lambdaDigits] using hα⟩
  | succ m ih =>
      obtain ⟨a, w, hw⟩ := ih
      let P := lambdaDigits x a
      let b := -ρ w
      have hP : ρ P = 1 := lambdaDigits_red ρ hx a
      have hb : ρ (b.val : 𝓞 K) = b := by rw [map_natCast, ZMod.natCast_zmod_val]
      obtain ⟨z, hz⟩ := digit_linear_mod x m b.val
      obtain ⟨y, hy⟩ : x ∣ w + P * (b.val : 𝓞 K) := by
        apply (hker _).mpr
        rw [map_add, map_mul, hP, one_mul, hb, add_neg_cancel]
      refine ⟨Fin.snoc a b, y - P * z, ?_⟩
      rw [lambdaDigits_snoc]
      change α - P * (1 - x ^ (m + 2)) ^ b.val = x ^ (m + 3) * (y - P * z)
      rw [show x ^ (m + 3) = x ^ (m + 2) * x from pow_succ _ _] at hz ⊢
      linear_combination hw - P * hz + x ^ (m + 2) * hy

private theorem lambdaDigits_injective
    (ρ : 𝓞 K →+* ZMod l) (x : 𝓞 K) (hx0 : x ≠ 0) (hker : ∀ a, x ∣ a ↔ ρ a = 0)
    (m : ℕ) (a b : Fin m → ZMod l)
    (hab : x ^ (m + 2) ∣ lambdaDigits x a - lambdaDigits x b) : a = b := by
  have hx : ρ x = 0 := (hker _).mp dvd_rfl
  induction m with
  | zero => exact Subsingleton.elim a b
  | succ m ih =>
      have hsmall : x ^ (m + 2) ∣ lambdaDigits x (Fin.init a) - lambdaDigits x (Fin.init b) := by
        have hlarge := (pow_dvd_pow x (show m + 2 ≤ m + 1 + 2 by omega)).trans hab
        convert dvd_add (dvd_sub hlarge (lambdaDigits_init_congr x a)) (lambdaDigits_init_congr x b) using 1
        ring
      have hi : Fin.init a = Fin.init b := ih _ _ hsmall
      obtain ⟨z, hz⟩ := hab
      rw [lambdaDigits_init, lambdaDigits_init, hi] at hz
      let P := lambdaDigits x (Fin.init b)
      let av := (a (Fin.last m)).val
      let bv := (b (Fin.last m)).val
      obtain ⟨u, hu⟩ := digit_linear_mod x m av
      obtain ⟨v, hv⟩ := digit_linear_mod x m bv
      change P * (1 - x ^ (m + 2)) ^ av - P * (1 - x ^ (m + 2)) ^ bv = x ^ (m + 3) * z at hz
      have hC : x ∣ P * ((bv : 𝓞 K) - av) := by
        refine ⟨z - P * (u - v), mul_left_cancel₀ (pow_ne_zero (m + 2) hx0) ?_⟩
        rw [show x ^ (m + 3) = x ^ (m + 2) * x from pow_succ _ _] at hz hu hv
        linear_combination hz - P * hu + P * hv
      have hC' := (hker _).mp hC
      have hP : ρ P = 1 := lambdaDigits_red ρ hx _
      rw [map_mul, hP, one_mul, map_sub, map_natCast, map_natCast] at hC'
      have hlast : a (Fin.last m) = b (Fin.last m) := by
        simpa only [av, bv, ZMod.natCast_zmod_val] using (sub_eq_zero.mp hC').symm
      rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, hi, hlast]

private theorem lambda_ne_zero' (hζ : IsPrimitiveRoot ζ l) : hζ.lambda ≠ 0 := by
  intro h
  change 1 - hζ.toInteger = 0 at h
  exact hζ.ne_one (Fact.out : l.Prime).one_lt
    (congrArg (fun z : 𝓞 K ↦ (z : K)) (sub_eq_zero.mp h).symm)

def lambdaPowProd (hζ : IsPrimitiveRoot ζ l) (a : Fin (l - 1) → ZMod l) : 𝓞 K :=
  ∏ i : Fin (l - 1), (1 - hζ.lambda ^ (i.1 + 2)) ^ (a i).val

/-- Defining formula of `lambdaPowProd`: the product is `∏ i : Fin (l - 1), (1 - λ ^ (i.1 + 2)) ^
(a i).val`, i.e. `∏_{k = 2}^{l} (1 - λ ^ k) ^ a_k` with `k = i.1 + 2`. -/
theorem lambdaPowProd_def (hζ : IsPrimitiveRoot ζ l) (a : Fin (l - 1) → ZMod l) :
    lambdaPowProd hζ a = ∏ i : Fin (l - 1), (1 - hζ.lambda ^ (i.1 + 2)) ^ (a i).val := rfl

theorem lambdaPowProd_one_iff (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l)
    (a : Fin (l - 1) → ZMod l) :
    hζ.lambda ^ (l + 1) ∣ lambdaPowProd hζ a - 1 ↔ a = 0 := by
  have hm : l - 1 + 2 = l + 1 := by have := (Fact.out : l.Prime).two_le; omega
  have hz : lambdaDigits hζ.lambda (0 : Fin (l - 1) → ZMod l) = 1 := by simp [lambdaDigits]
  constructor
  · intro ha
    apply lambdaDigits_injective (lambdaRed hodd hζ) hζ.lambda (lambda_ne_zero' hζ)
      (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ)
    rw [hz, hm]
    exact ha
  · rintro rfl
    change hζ.lambda ^ (l + 1) ∣ lambdaDigits hζ.lambda (0 : Fin (l - 1) → ZMod l) - 1
    rw [hz, sub_self]
    exact dvd_zero _

theorem lambdaPowProd_congr_iff (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l)
    (a b : Fin (l - 1) → ZMod l) :
    hζ.lambda ^ (l + 1) ∣ lambdaPowProd hζ a - lambdaPowProd hζ b ↔ a = b := by
  have hm : l - 1 + 2 = l + 1 := by have := (Fact.out : l.Prime).two_le; omega
  constructor
  · intro h
    apply lambdaDigits_injective (lambdaRed hodd hζ) hζ.lambda (lambda_ne_zero' hζ)
      (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ)
    rw [hm]
    exact h
  · rintro rfl
    rw [sub_self]
    exact dvd_zero _

theorem existsUnique_factorization_mod_lambda_pow (hodd : l ≠ 2) (hζ : IsPrimitiveRoot ζ l)
    (α : 𝓞 K) (hα : hζ.lambda ^ 2 ∣ α - 1) :
    ∃! a : Fin (l - 1) → ZMod l, hζ.lambda ^ (l + 1) ∣ α - lambdaPowProd hζ a := by
  have hm : l - 1 + 2 = l + 1 := by have := (Fact.out : l.Prime).two_le; omega
  obtain ⟨a, ha⟩ := lambdaDigits_exists (lambdaRed hodd hζ) hζ.lambda
    (lambda_dvd_iff_lambdaRed_eq_zero hodd hζ) α hα (l - 1)
  rw [hm] at ha
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  apply (lambdaPowProd_congr_iff hodd hζ b a).mp
  change hζ.lambda ^ (l + 1) ∣ α - lambdaPowProd hζ a at ha
  change hζ.lambda ^ (l + 1) ∣ α - lambdaPowProd hζ b at hb
  convert dvd_sub ha hb using 1
  ring

end IsPrimitiveRoot
