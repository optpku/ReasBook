/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.UniformErrors
import Book.Continuation

open Filter Topology
noncomputable section
namespace BFGS.Sextic.Poly
variable {P : Inverse} {K : ℝ} {w : Args}

theorem Region.even_xy (h : Region P K w) :
    (pe P w).1 = 1 - a w ^ 3 * X P w ∧ (pe P w).2 = a w ^ 2 * Vy P w := by
  have x : (pe P w).1 + a w ^ 3 * X P w = 1 := congrArg Prod.fst h.e
  have y : (pe P w).2 + a w ^ 3 * Y P w = t w * a w ^ 2 := congrArg Prod.snd h.e
  exact ⟨eq_sub_of_add_eq x, by rw [Vy]; linear_combination y⟩

theorem Region.odd_xy (h : Region P K w) :
    (po P w).1 = a w ^ 3 * L P w ∧ (po P w).2 = 1 + a w ^ 3 * M P w := by
  have x : (po P w).1 + b w ^ 3 * U P w = z w * a w ^ 3 := congrArg Prod.fst h.o
  have y : (po P w).2 + b w ^ 3 * V P w = 1 := congrArg Prod.snd h.o
  rw [b, z] at x
  rw [b] at y
  constructor
  · rw [L, L₃]; linear_combination x
  · rw [M]; linear_combination y

theorem Region.lengths (h : Region P K w) :
    A₀ P w = 1 + a w ^ 3 * A₃ P w ∧ B₀ P w = 1 + a w ^ 3 * B₃ P w ∧ C₀ P w = 1 + a w ^ 3 * C₃ P w := by
  have x : (pn P w).1 + n w ^ 3 * W P w = 1 := congrArg Prod.fst h.r
  have y : (pn P w).2 + n w ^ 3 * B P w = u w * n w ^ 2 := congrArg Prod.snd h.r
  rw [n] at x y
  refine ⟨norm_expansion (U := -X P w) ?_ h.even_xy.2, odd_expansion h.odd_xy.1 h.odd_xy.2, ?_⟩
  · rw [h.even_xy.1]; ring
  · unfold C₀ C₃
    apply norm_expansion
    · linear_combination x
    · linear_combination y

theorem Region.residuals (h : Region P K w) :
    Y P w = 1 + a w ^ 3 * Y₃ P w ∧ U P w = a w ^ 3 * H P w ∧ H P w = 6 * (c w - t w) + a w ^ 3 * H₃ P w := by
  refine ⟨Calc.even_y (a w) (pe P w).1 (pe P w).2 (X P w) (Y P w) (Vy P w) (Y₃ P w) h.even_xy.1 h.even_xy.2 rfl rfl, ?_⟩
  exact Calc.odd_x (a w) (c w) (t w) (d w) (po P w).1 (po P w).2 (U P w) (L P w) (L₃ P w) (M P w) (d₃ w) (H P w) (H₃ P w)
    h.odd_xy.1 h.odd_xy.2 rfl rfl rfl rfl rfl

set_option maxHeartbeats 650000 in
theorem Region.recover (h : Region P K w) (hK : 0 < K)
    (hc : c w = 1 + a w ^ 3 * F P w) (hu : u w = t w * (6 * (1 - t w) + a w ^ 3 * G P w))
    (ha : a w ≠ 0) (ht : 0 < t w) :
    n w ≠ 0 ∧ Link (8 * K) (a w) (t w) (z w) (n w) (u w) (v w)
      (P.pt (argE w)) (P.pt (argO w)) (P.pt (argN w)) := by
  have hn : n w ≠ 0 := mul_ne_zero (mul_ne_zero h.cc.ne' ht.ne') (pow_ne_zero 6 ha)
  have hb : b w ≠ 0 := mul_ne_zero (mul_ne_zero ht.ne' (pow_ne_zero 3 ha)) h.dd.ne'
  obtain ⟨hD, hd, hz⟩ := Calc.quotients (a w) (c w) (t w) (u w) (v w) (D w) (d w) (z w)
    (n w) rfl (D₃ w) (d₃ w) (z₃ w) rfl rfl rfl rfl rfl rfl h.denom h.dd.ne'
  have h3 : b w * z w * a w ^ 3 ≠ a w := by
    intro eq
    apply h.transv
    apply mul_right_cancel₀ ha
    rw [b] at eq
    linear_combination eq
  have h4 : b w ≠ u w * n w ^ 3 := by
    have hx := (Calc.intersection (a w) (c w) (t w) (u w) (v w) (D w) (d w) (z w)
      (n w) (b w) rfl rfl hD hd hz).1
    apply sub_ne_zero.mp
    rw [hx]
    exact mul_ne_zero (mul_ne_zero ht.ne' (pow_ne_zero 3 ha)) h.dd'.ne'
  obtain ⟨hy, hx, hh⟩ := h.residuals
  have e1 := Calc.line_one (a w) (c w) (t w) (u w) (d w) (z w) (X P w) (Y P w)
    (U P w) (V P w) (Y₃ P w) (z₃ w) (F P w) hy rfl rfl hc
  have e2 := Calc.line_two (a w) (c w) (t w) (u w) (v w) (D w) (d w) (n w)
    (U P w) (V P w) (W P w) (B P w) (H P w) (H₃ P w) (d₃ w) (D₃ w) (F P w) (R P w)
    (G P w) rfl hx hh rfl rfl hc rfl rfl hu (mul_ne_zero h.dd'.ne' (pow_ne_zero 2 h.cc.ne'))
  have hbd := h.bounded
  unfold total at hbd
  obtain ⟨la, lb, lc⟩ := h.lengths
  have err := pair_error (b := b w) (n := n w) (d₃ := d₃ w) hK ht h.dd h.cc
    la lb lc rfl hc rfl rfl h.lower h.r1 h.r2
    (show |errA P w| ≤ K by linarith only [hbd, abs_nonneg (errB P w)])
    (show |errB P w| ≤ K by linarith only [hbd, abs_nonneg (errA P w)]) h.radius
  refine ⟨hn, link_of_equations (a w) (c w) (t w) (u w) (v w) (D w) (d w) (z w)
    (n w) (b w) P (8 * K) rfl rfl hD hd hz h3 h4 hb h.e h.o h.r e1 e2 ?_ ?_ ?_⟩
  · rw [norm_pt]
    change 3 / 4 * |a w| ≤ |a w| * A₀ P w ∧ |a w| * A₀ P w ≤ 2 * |a w|
    rw [mul_comm |a w|]
    exact ⟨mul_le_mul_of_nonneg_right h.lower (abs_nonneg _),
      mul_le_mul_of_nonneg_right h.upper (abs_nonneg _)⟩
  · simp only [norm_pt]
    exact err.1
  · simp only [norm_pt]
    exact err.2

theorem coefficients : Nonempty Coefficients := by
  obtain ⟨P⟩ := inverse_exists
  obtain ⟨K, hK, hb⟩ := exists_bound P
  refine ⟨⟨F P, G P, z₃, fun a t => P.pt (evenArg a t), 8 * K,
    fun j y _ => F_reg P j y, fun j y _ => G_reg P j y, fun j y _ => z₃_reg j y, ?_⟩⟩
  intro j y hy
  filter_upwards [near P j y (hb j y hy)] with w hw
  intro eq ha ht
  obtain ⟨hn, hl⟩ := hw.recover hK eq.1 eq.2 ha ht
  exact ⟨hn, P.pt (argO w), hl⟩

end BFGS.Sextic.Poly
