/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Combine
public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Factors
public import NumberFields_Keune_2023.Ch9.Proposition_9_120
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Theorem 9.70 · Keune, *Number Fields* -/

@[expose] public section

namespace NFSign
open DirichletCharacter

set_option maxHeartbeats 1300000 in
lemma good_disc (m : ℤ) (hm : Squarefree m) (N : ℕ) [NeZero N]
    (hN : N = (quadraticDiscriminant m).natAbs) :
    ∀ χ : DirichletCharacter ℂ N, χ.IsQuadratic → χ.IsPrimitive → Good χ := by
  induction m using (measure (fun t : ℤ => t.natAbs)).wf.induction generalizing N with
  | h m ih =>
    by_cases hle : m.natAbs ≤ 2
    · have hm0 := hm.ne_zero
      have h : N = 1 ∨ N = 4 ∨ N = 8 := by
        unfold quadraticDiscriminant at hN
        split at hN <;> omega
      rcases h with rfl|rfl|rfl
      · exact fun χ _ _ => good_one χ
      · intro χ _ hp; rw [classify4 χ hp];exact good_four
      · intro χ _ hp
        rcases classify8 χ hp with rfl|rfl
        · exact good_eight.1
        · exact good_eight.2
    obtain ⟨p,b,hp,ho,_,hb,hlt,hd,hc⟩ := NFQuad.star_fact m hm (by omega)
    have e : N = Nat.lcm p (quadraticDiscriminant b).natAbs :=
      hN.trans (hd.trans hc.lcm_eq_mul.symm)
    clear hN
    subst N
    letI : NeZero (quadraticDiscriminant b).natAbs := ⟨quadraticDiscriminant_natAbs_neZero hb⟩
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero (Nat.lcm p (quadraticDiscriminant b).natAbs) := ⟨by rw [hc.lcm_eq_mul];exact mul_ne_zero hp.ne_zero (quadraticDiscriminant_natAbs_neZero hb)⟩
    exact good_lcm ho hc (ih b hlt hb _ rfl)

set_option maxHeartbeats 1300000 in
lemma signed_root (d : ℤ) (z : ℂ) (hz : z ^ 2 = (d : ℂ)) (r : ℝ) (hr : 0 < r)
    (he : z = (r : ℂ) ∨ z = (r : ℂ) * Complex.I) :
    z = if 0 ≤ d then (Real.sqrt (d : ℝ) : ℂ)
      else (Real.sqrt (-(d : ℝ)) : ℂ) * Complex.I := by
  rcases he with rfl|rfl
  · have e : r^2 = (d:ℝ) := by exact_mod_cast hz
    have hd : 0 ≤ d := by exact_mod_cast (show (0:ℝ) ≤ d by rw [← e]; positivity)
    rw [if_pos hd,← e,Real.sqrt_sq hr.le]
  · rw [mul_pow,Complex.I_sq,_root_.mul_neg_one] at hz
    have e : -(r^2) = (d:ℝ) := by exact_mod_cast hz
    have hd : d < 0 := by exact_mod_cast (show (d:ℝ) < 0 by rw [← e]; exact neg_neg_of_pos (by positivity))
    rw [if_neg hd.not_ge,← e,neg_neg,Real.sqrt_sq hr.le]
end NFSign

namespace DirichletCharacter

set_option maxHeartbeats 1300000 in
theorem gaussSum_quadratic_eq_discriminant_sqrt (m : ℤ) (hm : Squarefree m) (hm1 : m ≠ 1)
    [NeZero (quadraticDiscriminant m).natAbs]
    (χ : DirichletCharacter ℂ (quadraticDiscriminant m).natAbs)
    (hquad : χ.IsQuadratic) (hne : χ ≠ 1) (hprim : χ.IsPrimitive)
    (hneg : χ (-1) = (Int.sign m : ℂ)) :
    gaussSum χ ZMod.stdAddChar =
      if 0 ≤ quadraticDiscriminant m then (Real.sqrt (quadraticDiscriminant m : ℝ) : ℂ)
      else (Real.sqrt (-(quadraticDiscriminant m : ℝ)) : ℂ) * Complex.I := by
  have hs := gaussSum_sq_eq_quadraticDiscriminant m hm hm1 χ hquad hne hprim hneg
  obtain ⟨r,hr,e⟩ := (NFSign.good_disc m hm _ rfl χ hquad hprim).1
  apply NFSign.signed_root _ _ hs r hr
  rw [e]
  split <;> simp

end DirichletCharacter
