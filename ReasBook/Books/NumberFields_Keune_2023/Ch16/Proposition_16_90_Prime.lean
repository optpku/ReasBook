/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_55_GaussianLambda
public import NumberFields_Keune_2023.Ch16.Definition_16_88
public import NumberFields_Keune_2023.Ch16.Remark_16_86
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

lemma lambda_ne_zero : ℓ ≠ 0 := by decide

lemma lambda_dvd (a : GaussianInt) : ℓ ∣ a ↔ a.re % 2 = a.im % 2 := by
  have hl : ℓ = (⟨1,1⟩ : GaussianInt) := rfl
  rw [hl]
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    simp
    omega
  · intro h
    refine ⟨⟨(a.re+a.im)/2,(a.im-a.re)/2⟩,?_⟩
    ext <;> simp <;> omega

lemma residue_cases (a : GaussianInt) : ℓ ∣ a ∨ ℓ ∣ a - 1 := by
  rw [lambda_dvd,lambda_dvd]
  simp
  omega

lemma lambda_prime : Prime ℓ := by
  have h1 : ¬ℓ ∣ 1 := by rw [lambda_dvd]; decide
  refine ⟨lambda_ne_zero,fun h => h1 h.dvd,?_⟩
  intro a b hab
  rcases residue_cases a with ha|ha
  · exact Or.inl ha
  right
  have h := dvd_sub hab (dvd_mul_of_dvd_left ha b)
  rwa [sub_mul,one_mul,sub_sub_cancel] at h

/-- The finite prime of the Gaussian integers defined by 1+i. -/
def place : HeightOneSpectrum GaussianInt :=
  ⟨Ideal.span {ℓ},(Ideal.span_singleton_prime lambda_ne_zero).mpr lambda_prime,
    Ideal.span_singleton_eq_bot.not.mpr lambda_ne_zero⟩

lemma outside {a : GaussianInt} (h : IsPrimary a) : a ∉ place.asIdeal := by
  have h1 : ℓ ∣ a-1 := dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) h
  intro ha
  have h2 : ℓ ∣ a := Ideal.mem_span_singleton.mp ha
  have h3 := dvd_sub h2 h1
  rw [sub_sub_cancel] at h3
  exact lambda_prime.not_unit (isUnit_of_dvd_one h3)

lemma primary_ne_zero {a : GaussianInt} (h : IsPrimary a) : a ≠ 0 := by
  rintro rfl
  exact outside h (Ideal.zero_mem _)

lemma iota_sq : iota ^ 2 = (-1 : GaussianIntˣ) := by decide
lemma iota_four : iota ^ 4 = (1 : GaussianIntˣ) := by decide

end GaussianInt.Quartic
