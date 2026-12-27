/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic

@[expose] public noncomputable section
namespace RealQuadratic

set_option maxHeartbeats 1600000 in
private lemma even_of_sq_eq_two_mul (t u : ℤ) (h : t ^ 2 = 2 * u) :
    ∃ k : ℤ, t = 2 * k := by
  by_cases he : t = 2 * (t / 2)
  · exact ⟨t / 2, he⟩
  · have ho : t = 2 * (t / 2) + 1 := by omega
    generalize t / 2 = k at ho
    rw [ho] at h
    ring_nf at h
    omega

set_option maxHeartbeats 1600000 in
lemma unit_mat {D a b c X Y : ℤ}
    (hD : 0 < D) (ha : 0 < a)
    (hd : b ^ 2 - 4 * a * c = D)
    (hn : X ^ 2 - D * Y ^ 2 = 4 ∨ X ^ 2 - D * Y ^ 2 = -4)
    (x y v : ℝ)
    (hx : x = (-(b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (a : ℝ)))
    (hy : y = (-(b : ℝ) - Real.sqrt (D : ℝ)) / (2 * (a : ℝ)))
    (hv : v = ((X : ℝ) + (Y : ℝ) * Real.sqrt (D : ℝ)) / 2)
    (h1 : 1 < x) (hy1 : -1 < y) (hy0 : y < 0) (hv1 : 1 < v) :
    ∃ p q r s : ℤ,
      (p*s-q*r = 1 ∨ p*s-q*r = -1) ∧
      0 < q ∧ 0 ≤ s ∧ s ≤ q ∧
      (q:ℝ)*x+s = v ∧
      (p:ℝ)*x+r = x*v ∧
      (p:ℝ)*y+r = y*((q:ℝ)*y+s) := by
  -- Record the sign of the norm.
  obtain ⟨m, hm, hn'⟩ : ∃ m : ℤ,
      (m = 1 ∨ m = -1) ∧ X^2 - D*Y^2 = 4*m := by
    rcases hn with hn | hn
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩

  -- The discriminant and norm equations imply that X - bY is even.
  have ht : (X - b*Y)^2 =
      2 * (2*m - 2*a*c*Y^2 - b*Y*(X - b*Y)) := by
    linear_combination hn' - Y^2 * hd
  obtain ⟨p, hp⟩ := even_of_sq_eq_two_mul _ _ ht

  let q : ℤ := a*Y
  let r : ℤ := -c*Y
  let s : ℤ := p + b*Y

  -- Compute the determinant without dividing in ℤ.
  have hdet : p*s - q*r = m := by
    have h4 : 4 * (p*s - q*r - m) = 0 := by
      dsimp [s, q, r]
      linear_combination hn' - Y^2 * hd - (X + b*Y + 2*p) * hp
    omega
  have hdet' : p*s - q*r = 1 ∨ p*s - q*r = -1 := by
    rw [hdet]
    exact hm

  -- Transfer the algebraic identities to ℝ.
  have hDR : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD
  have haR : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
  have hdR : (b:ℝ)^2 - 4*(a:ℝ)*(c:ℝ) = (D:ℝ) := by
    exact_mod_cast hd
  have hnR : (X:ℝ)^2 - (D:ℝ)*(Y:ℝ)^2 = 4*(m:ℝ) := by
    exact_mod_cast hn'
  have hpR : (X:ℝ) - (b:ℝ)*(Y:ℝ) = 2*(p:ℝ) := by
    exact_mod_cast hp
  have hqR : (q:ℝ) = (a:ℝ)*(Y:ℝ) := by simp [q]
  have hrR : (r:ℝ) = -(c:ℝ)*(Y:ℝ) := by simp [r]
  have hsR : (s:ℝ) = (p:ℝ) + (b:ℝ)*(Y:ℝ) := by simp [s]
  have hsqrt : (Real.sqrt (D:ℝ))^2 = (D:ℝ) :=
    Real.sq_sqrt hDR.le

  -- Introduce the conjugate of v.
  let w : ℝ := ((X:ℝ) - (Y:ℝ)*Real.sqrt (D:ℝ))/2
  have hvw : v*w = (m:ℝ) := by
    dsimp [w]
    rw [hv]
    linear_combination hnR / 4 - (Y:ℝ)^2 * hsqrt / 4

  -- Since v > 1 and vw = ±1, we have -1 < w < 1.
  have hmlo : (-1:ℝ) ≤ (m:ℝ) := by
    exact_mod_cast (show (-1:ℤ) ≤ m by omega)
  have hmhi : (m:ℝ) ≤ 1 := by
    exact_mod_cast (show m ≤ (1:ℤ) by omega)
  have hvpos : 0 < v := by linarith
  have hwlo : -1 < w := by
    by_contra! hw
    have hmul := mul_nonneg hvpos.le
      (show 0 ≤ -1 - w by linarith)
    nlinarith [hvw, hmlo]
  have hwhi : w < 1 := by
    by_contra! hw
    have hmul := mul_nonneg hvpos.le
      (show 0 ≤ w - 1 by linarith)
    nlinarith [hvw, hmhi]

  -- v - w = Y sqrt(D) > 0, hence Y > 0.
  have hdiff : v - w = (Y:ℝ)*Real.sqrt (D:ℝ) := by
    dsimp [w]
    rw [hv]
    ring
  have hYR : 0 < (Y:ℝ) := by
    by_contra! hY
    have hmul := mul_nonpos_of_nonpos_of_nonneg hY
      (Real.sqrt_nonneg (D:ℝ))
    linarith [hdiff, hwhi, hv1]
  have hY : 0 < Y := by exact_mod_cast hYR
  have hq : 0 < q := by
    dsimp [q]
    exact mul_pos ha hY
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq

  -- Clear the denominators in the definitions of x and y.
  have hden : (2:ℝ)*(a:ℝ) ≠ 0 := by positivity
  have hzx : 2*(a:ℝ)*x + (b:ℝ) = Real.sqrt (D:ℝ) := by
    have h := (eq_div_iff hden).mp hx
    linarith
  have hzy : 2*(a:ℝ)*y + (b:ℝ) = -Real.sqrt (D:ℝ) := by
    have h := (eq_div_iff hden).mp hy
    linarith

  -- The two conjugate linear identities.
  have hxv : (q:ℝ)*x + (s:ℝ) = v := by
    rw [hqR, hsR, hv]
    linear_combination (Y:ℝ) * hzx / 2 - hpR / 2
  have hyw : (q:ℝ)*y + (s:ℝ) = w := by
    dsimp [w]
    rw [hqR, hsR]
    linear_combination (Y:ℝ) * hzy / 2 - hpR / 2

  -- Since s = w - qy and -1 < y < 0, obtain -1 < s < q+1.
  have hsloR : (-1:ℝ) < (s:ℝ) := by
    have hmul := mul_neg_of_pos_of_neg hqpos hy0
    linarith [hyw, hwlo]
  have hshiR : (s:ℝ) < (q:ℝ) + 1 := by
    have hmul := mul_pos hqpos (show 0 < y + 1 by linarith)
    nlinarith [hyw, hwhi]
  have hsloZ : (-1:ℤ) < s := by exact_mod_cast hsloR
  have hshiZ : s < q + 1 := by exact_mod_cast hshiR
  have hslo : 0 ≤ s := by omega
  have hshi : s ≤ q := by omega

  -- Both roots satisfy a z² + b z + c = 0.
  have root (z : ℝ)
      (hz : (2*(a:ℝ)*z + (b:ℝ))^2 = (D:ℝ)) :
      (a:ℝ)*z^2 + (b:ℝ)*z + (c:ℝ) = 0 := by
    have hmul : 4*(a:ℝ) *
        ((a:ℝ)*z^2 + (b:ℝ)*z + (c:ℝ)) = 0 := by
      linear_combination hz - hdR
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hxroot : (a:ℝ)*x^2 + (b:ℝ)*x + (c:ℝ) = 0 := by
    apply root
    rw [hzx, hsqrt]
  have hyroot : (a:ℝ)*y^2 + (b:ℝ)*y + (c:ℝ) = 0 := by
    apply root
    rw [hzy, neg_sq, hsqrt]

  -- The matrix acts on either root by the same algebraic identity.
  have action (z : ℝ)
      (hz : (a:ℝ)*z^2 + (b:ℝ)*z + (c:ℝ) = 0) :
      (p:ℝ)*z + (r:ℝ) = z*((q:ℝ)*z + (s:ℝ)) := by
    rw [hqR, hrR, hsR]
    linear_combination -(Y:ℝ) * hz

  refine ⟨p, q, r, s, hdet', hq, hslo, hshi, hxv, ?_, ?_⟩
  · rw [action x hxroot, hxv]
  · exact action y hyroot

end RealQuadratic
