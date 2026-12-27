/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Ramification
public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Two
public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Factors

@[expose] public noncomputable section
namespace NFQuad
open NumberField IsCyclotomicExtension
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L]

set_option maxHeartbeats 1800000 in
lemma two_roots (h : 8 ∣ n) :
    (∃ x : L, x^2 = 2) ∧ (∃ y : L, y^2 = -2) := by
  obtain ⟨z,hz⟩ := get_root n L 8 (by decide) h
  have h4 : z^4 = -1 := (show IsPrimitiveRoot (z^4) 2 from
    hz.pow_of_dvd (p := 4) (by decide) (by decide)).eq_neg_one_of_two_right
  refine ⟨⟨z-z^3,?_⟩,⟨z+z^3,?_⟩⟩
  · linear_combination (z^2-2)*h4
  · linear_combination (z^2+2)*h4

set_option maxHeartbeats 1800000 in
lemma small_square (m : ℤ) (hm : Squarefree m) (hle : m.natAbs ≤ 2) :
    (∃ x : L, x^2 = (m:L)) ↔ (quadraticDiscriminant m).natAbs ∣ n := by
  have hm0 := hm.ne_zero
  have hor : m = 1 ∨ m = -1 ∨ (m = 2 ∨ m = -2) := by omega
  rcases hor with rfl|rfl|he
  · simp [quadraticDiscriminant]
  · simpa [quadraticDiscriminant] using minus_level n L
  have hd : (quadraticDiscriminant m).natAbs = 8 := by
    rcases he with rfl|rfl <;> norm_num [quadraticDiscriminant]
  rw [hd]
  constructor
  · rintro ⟨x,hx⟩
    have h2 := square_forces_dvd n L 2 m hm (by rcases he with rfl|rfl <;> norm_num) x hx
    exact eight_level n L x (by rw [hx];rcases he with rfl|rfl <;> norm_num) h2
  · intro h
    obtain ⟨h1,h2⟩ := two_roots n L h
    rcases he with rfl|rfl
    · simpa using h1
    · simpa using h2

set_option maxHeartbeats 1800000 in
lemma all_square (m : ℤ) (hm : Squarefree m) :
    (∃ x : L, x^2 = (m:L)) ↔ (quadraticDiscriminant m).natAbs ∣ n := by
  induction m using (measure (fun t : ℤ => t.natAbs)).wf.induction with
  | h m ih =>
    by_cases hle : m.natAbs ≤ 2
    · exact small_square n L m hm hle
    obtain ⟨p,b,hp,ho,hmb,hb,hlt,hd,hc⟩ := star_fact m hm (by omega)
    letI : Fact p.Prime := ⟨hp⟩
    have ihb := ih b hlt hb
    rw [hd]
    constructor
    · rintro ⟨x,hx⟩
      have hdv : (p:ℤ) ∣ m := by rw [hmb];apply dvd_mul_of_dvd_left; unfold starP;split <;> simp
      have hp' := square_forces_dvd n L p m hm hdv x hx
      obtain ⟨z,hz⟩ := star_square n L p ho hp'
      apply hc.mul_dvd_of_dvd_of_dvd hp'
      apply ihb.mp
      have hs : (starP p : L) ≠ 0 := by
        have h0 : starP p ≠ 0 := by intro hh; rw [hmb,hh,zero_mul] at hm;exact hm.ne_zero rfl
        exact_mod_cast h0
      refine ⟨x/z,?_⟩
      rw [div_pow,hx,hz,hmb,Int.cast_mul,mul_div_cancel_left₀ _ hs]
    · intro h
      obtain ⟨z,hz⟩ := star_square n L p ho ((dvd_mul_right _ _).trans h)
      obtain ⟨x,hx⟩ := ihb.mpr ((dvd_mul_left _ _).trans h)
      exact ⟨z*x,by rw [mul_pow,hz,hx,hmb,Int.cast_mul]⟩
end NFQuad
