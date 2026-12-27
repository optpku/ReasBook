/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

namespace RealQuadratic

/-- `fieldDisc m` is the discriminant `D_m` of the quadratic field `ℚ(√m)`: it is `m` when
`m ≡ 1 (mod 4)` and `4 * m` otherwise.  Note that for `m > 1` this is the discriminant of a
quadratic number, so `√(D_m)` is irrational. -/
def fieldDisc (m : ℕ) : ℤ := if m % 4 = 1 then (m : ℤ) else 4 * (m : ℤ)

/-- The discriminant `D_m` of `ℚ(√m)` is the value of the explicit case distinction defining it:
`D_m = m` for `m ≡ 1 (mod 4)` and `D_m = 4 * m` otherwise. -/
theorem fieldDisc_def (m : ℕ) :
    fieldDisc m = if m % 4 = 1 then (m : ℤ) else 4 * (m : ℤ) := rfl

/-- The discriminant `D_m` of `ℚ(√m)` is positive for `m > 1`, so that its square root is a
genuine real number and `ℚ(√m)` is a real quadratic field. -/
theorem fieldDisc_pos {m : ℕ} (hm : 1 < m) : 0 < fieldDisc m := by unfold fieldDisc; split <;> positivity

structure Reduced (D : ℤ) where
  /-- The leading coefficient `a` of the normalized integral equation of `γ`. -/
  a : ℤ
  /-- The linear coefficient `b` of the normalized integral equation of `γ`. -/
  b : ℤ
  /-- The constant coefficient `c` of the normalized integral equation of `γ`. -/
  c : ℤ

  a_pos : 0 < a

  isPrimitive : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d
  /-- The defining property `b ^ 2 - 4 * a * c = D` of the discriminant. -/
  disc_eq : b ^ 2 - 4 * a * c = D

  reduced_lower : 0 < (b : ℝ) + Real.sqrt (D : ℝ)

  reduced_mid : (b : ℝ) + Real.sqrt (D : ℝ) < 2 * (a : ℝ)

  reduced_upper : 2 * (a : ℝ) < -(b : ℝ) + Real.sqrt (D : ℝ)

namespace Reduced

variable {D : ℤ}

/-- The real quadratic number `γ = (-b + √D) / (2 * a)` attached to a reduced triple of
discriminant `D`, i.e. the root of `a * X ^ 2 + b * X + c` in the real embedding of `ℚ(√D)`. -/
def toReal (γ : Reduced D) : ℝ :=
  (-(γ.b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (γ.a : ℝ))

/-- The Galois conjugate `γ' = (-b - √D) / (2 * a)` of the number attached to a reduced triple of
discriminant `D`; for a reduced number this is the other root of `a * X ^ 2 + b * X + c`. -/
def conj (γ : Reduced D) : ℝ :=
  (-(γ.b : ℝ) - Real.sqrt (D : ℝ)) / (2 * (γ.a : ℝ))

/-- The field norm `N γ = γ * γ' = c / a` of the number attached to a reduced triple, read as a
rational number. -/
def fieldNorm (γ : Reduced D) : ℚ := (γ.c : ℚ) / (γ.a : ℚ)

/-- Unfolding companion for `Reduced.toReal`: the number attached to a reduced triple is
`(-b + √D) / (2 * a)`. -/
theorem toReal_def (γ : Reduced D) :
    γ.toReal = (-(γ.b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (γ.a : ℝ)) := rfl

/-- Unfolding companion for `Reduced.conj`: the conjugate of the number attached to a reduced
triple is `(-b - √D) / (2 * a)`. -/
theorem conj_def (γ : Reduced D) :
    γ.conj = (-(γ.b : ℝ) - Real.sqrt (D : ℝ)) / (2 * (γ.a : ℝ)) := rfl

/-- Unfolding companion for `Reduced.fieldNorm`: the field norm of the number attached to a reduced
triple is `c / a`. -/
theorem fieldNorm_def (γ : Reduced D) : γ.fieldNorm = (γ.c : ℚ) / (γ.a : ℚ) := rfl

theorem fieldNorm_eq_mul_conj (γ : Reduced D) : (γ.fieldNorm : ℝ) = γ.toReal * γ.conj := by
  have ha : (γ.a : ℝ) ≠ 0 := by exact_mod_cast γ.a_pos.ne'
  have hD : (0 : ℝ) ≤ D := by
    by_contra! h
    have h0 := Real.sqrt_eq_zero_of_nonpos h.le
    have h₁ := γ.reduced_lower
    have h₂ := γ.reduced_upper
    rw [h0] at h₁ h₂
    have hpos : (0:ℝ) < γ.a := by exact_mod_cast γ.a_pos
    linarith
  have hd : (γ.b : ℝ)^2 - 4*(γ.a : ℝ)*γ.c = D := by exact_mod_cast γ.disc_eq
  dsimp [fieldNorm,toReal,conj]; push_cast
  field_simp
  nlinarith only [congrArg (fun x : ℝ ↦ x * γ.a) (Real.sq_sqrt hD),
    congrArg (fun x : ℝ ↦ x * γ.a) hd, Real.sq_sqrt hD, hd]

theorem toReal_injective {m : ℕ} (hm : 1 < m) (hsf : Squarefree m) :
    Function.Injective (toReal : Reduced (fieldDisc m) → ℝ) := by
  have hirr : Irrational (Real.sqrt (fieldDisc m : ℝ)) := by
    have hs : Irrational (Real.sqrt (m : ℝ)) := irrational_sqrt_natCast_iff.mpr fun ⟨t,ht⟩ ↦ by
      have hu := Nat.isUnit_iff.mp (hsf t (by rw [ht]))
      simp [hu] at ht; omega
    unfold fieldDisc; split
    · simpa using hs
    · push_cast
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
        show Real.sqrt (4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rintro ⟨q,hq⟩; exact hs ⟨q/2, by push_cast; linarith⟩
  intro γ δ heq
  have hγ : (γ.a : ℝ) ≠ 0 := by exact_mod_cast γ.a_pos.ne'
  have hδ : (δ.a : ℝ) ≠ 0 := by exact_mod_cast δ.a_pos.ne'
  change (-(γ.b : ℝ)+_)/(2*(γ.a : ℝ)) = (-(δ.b : ℝ)+_)/(2*(δ.a : ℝ)) at heq
  field_simp at heq
  have ha : γ.a = δ.a := by
    by_contra h
    apply hirr
    refine ⟨((δ.a:ℚ)*γ.b-(γ.a:ℚ)*δ.b)/((δ.a:ℚ)-γ.a), ?_⟩
    push_cast
    have hd : (δ.a : ℝ) - γ.a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    apply (div_eq_iff hd).mpr
    linarith only [heq]
  have hb : γ.b = δ.b := by
    rw [ha] at heq
    have hmul : (δ.a : ℝ)*(γ.b:ℝ) = (δ.a : ℝ)*(δ.b:ℝ) := by linarith only [heq]
    exact_mod_cast mul_left_cancel₀ hδ hmul
  have hc : γ.c = δ.c := by
    have eq := γ.disc_eq.trans δ.disc_eq.symm
    rw [ha,hb] at eq
    have eq' : (4*δ.a)*γ.c = (4*δ.a)*δ.c := by linarith only [eq]
    exact mul_left_cancel₀ (by have := δ.a_pos; positivity) eq'
  cases γ; cases δ; congr

end Reduced

def IsTypeA {D : ℤ} (γ : Reduced D) : Prop := γ.fieldNorm = -1

theorem isTypeA_iff {D : ℤ} (γ : Reduced D) : IsTypeA γ ↔ γ.c = -γ.a := by
  change (γ.c : ℚ) / (γ.a : ℚ) = -1 ↔ _
  rw [div_eq_iff (by exact_mod_cast γ.a_pos.ne' : (γ.a : ℚ) ≠ 0)]
  norm_cast; simp

/-- The type-`A` condition `N γ = -1` expressed on the real embedding: `γ * γ' = -1`. -/
theorem isTypeA_iff_mul_conj {D : ℤ} (γ : Reduced D) :
    IsTypeA γ ↔ γ.toReal * γ.conj = -1 := by
  change γ.fieldNorm = -1 ↔ _
  rw [← γ.fieldNorm_eq_mul_conj]
  exact_mod_cast Iff.rfl

namespace Reduced

/-- The golden ratio `(1 + √5) / 2`, the reduced real quadratic number of discriminant `5`
corresponding to the triple `(1, -1, -1)`: the norm `-1` unit of `ℤ[(1 + √5) / 2]`, and the
standard example of a type-`A` element of `Γ_5`. -/
def goldenRatio : Reduced 5 where
  a := 1
  b := -1
  c := -1
  a_pos := by decide
  isPrimitive := fun d h _ _ ↦ isUnit_of_dvd_one h
  disc_eq := by decide
  reduced_lower := by
    have h : (1:ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    norm_num; linarith
  reduced_mid := by
    have h : Real.sqrt (5:ℝ) < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num; linarith
  reduced_upper := by
    have h : (1:ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    norm_num; linarith

/-- The golden ratio is of type `A`: its field norm is `-1`, as for the fundamental unit of
`ℚ(√5)`. -/
theorem goldenRatio_isTypeA : IsTypeA goldenRatio := (isTypeA_iff goldenRatio).mpr rfl

end Reduced

end RealQuadratic
