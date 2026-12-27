/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Lemma 4.74 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace RealQuadratic

private lemma square_mod_four (x : ℕ) :
    x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases r : x % 4 <;> norm_num <;> omega

private lemma nat_sq_add_sq_of_int {n : ℕ} {a b : ℤ}
    (h : (n : ℤ) = a ^ 2 + b ^ 2) : n = a.natAbs ^ 2 + b.natAbs ^ 2 := by
  exact_mod_cast (show (n : ℤ) = (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 by
    simpa only [Int.natCast_natAbs, sq_abs] using h)

/-- The discriminant formula preserves representability by two squares.  If four times a
number is a sum of two squares, both coordinates are even. -/
private lemma fieldDisc_sum_squares (m : ℕ) :
    (∃ a b : ℕ, m = a ^ 2 + b ^ 2) ↔ ∃ x y : ℤ, fieldDisc m = x ^ 2 + y ^ 2 := by
  by_cases hm : m % 4 = 1
  · simp only [fieldDisc, if_pos hm]
    constructor
    · rintro ⟨a,b,h⟩
      exact ⟨a,b, by exact_mod_cast h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a.natAbs, b.natAbs, nat_sq_add_sq_of_int h⟩
  · simp only [fieldDisc, if_neg hm]
    constructor
    · rintro ⟨a,b,h⟩
      exact ⟨2*a, 2*b, by rw [h]; push_cast; ring⟩
    · rintro ⟨a,b,h⟩
      obtain ⟨u,v,huv⟩ : ∃ u v : ℕ, 4*m = u^2 + v^2 :=
        ⟨a.natAbs, b.natAbs, nat_sq_add_sq_of_int (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h)⟩
      have hmod : (u^2 % 4 + v^2 % 4) % 4 = 0 := by
        rw [← Nat.add_mod, ← huv]; omega
      rw [square_mod_four, square_mod_four] at hmod
      split_ifs at hmod with hu hv
      norm_num at hmod
      refine ⟨u/2, v/2, ?_⟩
      have hu' : u = 2*(u/2) := by omega
      have hv' : v = 2*(v/2) := by omega
      nlinarith only [huv, congrArg (· ^ 2) hu', congrArg (· ^ 2) hv']

theorem exists_typeA_with_coefficients {D : ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hD : D = (2 * (a : ℤ)) ^ 2 + (b : ℤ) ^ 2) :
    ∃ γ : Reduced D, IsTypeA γ ∧ γ.a = (a:ℤ) ∧ γ.b = -(b:ℤ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hD' : (D : ℝ) = (2 * (a : ℝ)) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hD
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D by rw [hD']; positivity)
  have hs := Real.sqrt_nonneg (D : ℝ)
  have h₁ : (b : ℝ) < Real.sqrt D := (sq_lt_sq₀ hb'.le hs).mp (by nlinarith [sq_pos_of_pos ha'])
  have h₂ : 2 * (a : ℝ) < Real.sqrt D :=
    (sq_lt_sq₀ (by positivity) hs).mp (by nlinarith [sq_pos_of_pos hb'])
  have h₃ : Real.sqrt D < 2 * (a : ℝ) + b :=
    (sq_lt_sq₀ hs (by positivity)).mp (by nlinarith [mul_pos ha' hb'])
  let γ : Reduced D := {
    a := a, b := -(b : ℤ), c := -(a : ℤ)
    a_pos := by exact_mod_cast ha
    isPrimitive := fun d ha hb _ ↦ hab.isCoprime.isUnit_of_dvd' ha (dvd_neg.mp hb)
    disc_eq := by rw [hD]; ring
    reduced_lower := by push_cast; linarith
    reduced_mid := by push_cast; linarith
    reduced_upper := by push_cast; linarith }
  refine ⟨γ, ?_,rfl,rfl⟩
  change ((-(a : ℤ) : ℤ) : ℚ) / (a : ℚ) = -1
  push_cast
  field_simp [show (a : ℚ) ≠ 0 by exact_mod_cast ha.ne']

private lemma typeA_of_representation {D : ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hD : D = (2 * (a : ℤ)) ^ 2 + (b : ℤ) ^ 2) :
    ∃ γ : Reduced D, IsTypeA γ := by
  obtain ⟨γ,hγ,-⟩ := exists_typeA_with_coefficients ha hb hab hD
  exact ⟨γ,hγ⟩

private lemma typeA_of_sq_add_sq {m x y : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (h : m = x ^ 2 + y ^ 2) : ∃ γ : Reduced (fieldDisc m), IsTypeA γ := by
  have hcop : Nat.Coprime x y := by
    apply Nat.isUnit_iff.mp
    apply hsf
    rw [h, sq, sq]
    exact dvd_add (mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
      (mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
  have hx : 0 < x := by
    by_contra! hn
    have hz : x = 0 := by omega
    simp [hz] at hcop
    simp [hz, hcop] at h; omega
  have hy : 0 < y := by
    by_contra! hn
    have hz : y = 0 := by omega
    simp [hz] at hcop
    simp [hz, hcop] at h; omega
  have hmod := congrArg (· % 4) h
  simp only [Nat.add_mod (x^2) (y^2), square_mod_four] at hmod
  suffices one_case : ∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → m = a^2 + b^2 →
      a % 2 = 0 → m % 4 = 1 → ∃ γ : Reduced (fieldDisc m), IsTypeA γ by
    by_cases hm4 : m % 4 = 1
    · by_cases hxe : x % 2 = 0
      · exact one_case x y hcop hx hy h hxe hm4
      · have hye : y % 2 = 0 := by split_ifs at hmod <;> omega
        exact one_case y x hcop.symm hy hx (by simpa [add_comm] using h) hye hm4
    · have hxo : Odd x := by
        rw [Nat.odd_iff]
        by_contra! hn
        have hxe : x % 2 = 0 := by omega
        have hye : y % 2 = 0 := by split_ifs at hmod <;> omega
        have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hxe) (Nat.dvd_of_mod_eq_zero hye)
        rw [hcop.gcd_eq_one] at hd
        omega
      apply typeA_of_representation hx (show 0 < 2*y by omega) (hxo.coprime_two_right.mul_right hcop)
      rw [fieldDisc, if_neg hm4, h]; push_cast; ring
  intro a b hcop ha hb hmab he hm4
  have heq : a = 2*(a/2) := by omega
  have hdiv : a/2 ∣ a := ⟨2, by omega⟩
  apply typeA_of_representation (a := a/2) (b := b) (by omega) hb (hcop.of_dvd_left hdiv)
  rw [fieldDisc, if_pos hm4, hmab]
  exact_mod_cast congrArg (fun t : ℕ ↦ t^2 + b^2) heq

theorem exists_typeA_iff_sq_add_sq (m : ℕ) (hm : 1 < m) (hsf : Squarefree m) :
    (∃ γ : Reduced (fieldDisc m), IsTypeA γ) ↔ ∃ a b : ℕ, m = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨γ,hγ⟩
    apply (fieldDisc_sum_squares m).mpr
    have hne : (γ.a : ℚ) ≠ 0 := by exact_mod_cast γ.a_pos.ne'
    have hc : γ.c = -γ.a := by
      change (γ.c : ℚ) / (γ.a : ℚ) = -1 at hγ
      have hcq := (div_eq_iff hne).mp hγ
      exact_mod_cast (show (γ.c : ℚ) = -(γ.a : ℚ) by simpa using hcq)
    refine ⟨2*γ.a, γ.b, ?_⟩
    calc
      fieldDisc m = γ.b ^ 2 - 4 * γ.a * γ.c := γ.disc_eq.symm
      _ = _ := by rw [hc]; ring
  · rintro ⟨x,y,h⟩
    exact typeA_of_sq_add_sq hm hsf h

theorem sq_add_sq_fieldDisc_iff (m : ℕ) :
    (∃ a b : ℕ, m = a ^ 2 + b ^ 2) ↔ ∃ x y : ℤ, fieldDisc m = x ^ 2 + y ^ 2 := fieldDisc_sum_squares m

end RealQuadratic
