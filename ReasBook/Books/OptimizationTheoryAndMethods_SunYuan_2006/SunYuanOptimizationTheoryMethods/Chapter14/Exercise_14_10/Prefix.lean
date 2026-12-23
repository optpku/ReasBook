/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_10.Tail

/-! # Starting the run

Write `δ = 2h` and `ε = 2b`. Choose the free initial multiplier
`(1/h,0)`. The first step goes to the upper left corner, with the ratio
strictly between 1/4 and 3/4. The second minimizer is on the top edge
and makes the two affine functions equal. It doubles the radius.
-/

noncomputable section

namespace SunYuan1410

def start (h y : ℝ) : Stage := ⟨2*h, y, h, pt (1/h) 0, -h, h⟩

def edge (b h y : ℝ) : Stage :=
  ⟨h, y, h, first, (1+b)*(y^2+2*y*h)-h, h⟩

def initialPhase (h y : ℝ) : Phase := ⟨y+h, 2*h, 1/4⟩

variable {b h y : ℝ}

theorem small_shift (_hb : 0 < b) (hs : b ≤ 1/64) (hh : 0 < h)
    (ht : h ≤ 1/512) (h0 : 0 ≤ y) (hy : y ≤ 2*h) :
    (1+b)*(y^2+2*y*h) ≤ h := by
  calc
    _ ≤ 2*((2*h)^2+2*(2*h)*h) := by gcongr; linarith
    _ ≤ h := by nlinarith only [mul_le_mul_of_nonneg_left ht hh.le, hh]

theorem start_step (hb : 0 < b) (hs : b ≤ 1/64) (hh : 0 < h) (ht : h ≤ 1/512)
    (h0 : 0 ≤ y) (hy : y ≤ h/4) : Step b (start h y) (edge b h (y+h)) := by
  have hq : coeff b (start h y).w = -(1/h) := by simp [coeff, start]
  have hl := small_shift hb hs hh ht h0 (show y ≤ 2*h by linarith)
  have hl' := small_shift hb hs hh ht (show 0 ≤ y+h by positivity) (show y+h ≤ 2*h by linarith)
  have hg : val b (2*h) (y^2) = 1+2*h-y^2 := by
    apply value_first
    linarith [mul_nonneg (show 0 ≤ 1+b by linarith) (mul_nonneg (show 0 ≤ 2*y by positivity) hh.le)]
  have hr : val b (2*h + -h) ((y+h)^2) = 1+(2*h + -h)-(y+h)^2 := by
    apply value_first
    linarith [mul_nonneg (show 0 ≤ 1+b by linarith)
      (mul_nonneg (show 0 ≤ 2*(y+h) by positivity) hh.le)]
  have hm : val b (2*h + -h) (y^2+2*y*h) = 1+(2*h + -h)-(y^2+2*y*h) :=
    value_first (by linarith)
  have hc : 1/h*h^2 = h := by field_simp
  have hp : (start h y).pred b = 2*h + 2*y*h := by
    rw [Stage.pred, hq]
    dsimp only [start]
    rw [model, hg, hm]
    linarith only [hc]
  have ha : (start h y).actual b = h + 2*y*h + h^2 := by
    unfold Stage.actual
    dsimp only [start]
    rw [hg, hr]
    ring
  have hpp : 0 < (start h y).pred b := by rw [hp]; positivity
  have hmid : 1/4 ≤ (start h y).ratio b ∧ (start h y).ratio b ≤ 3/4 := by
    rw [Stage.ratio, le_div_iff₀ hpp, div_le_iff₀ hpp, ha, hp]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hy hh.le,
      mul_le_mul_of_nonneg_left ht hh.le]
  refine ⟨hh, by dsimp [start]; rw [abs_neg, abs_of_pos hh],
    abs_of_pos hh, ?_, hpp, ?_, ?_, ?_⟩
  · intro u v hu hv
    rw [hq]
    dsimp only [start] at hu hv ⊢
    rw [model, model, hm]
    have he := le_max_left (1+(2*h+u)-(y^2+2*y*v))
      (1-(2*h+u)+(1+2*b)*(y^2+2*y*v))
    have hv2 : v^2 ≤ h^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    unfold val
    linarith only [he, (abs_le.mp hu).1,
      mul_le_mul_of_nonneg_left (abs_le.mp hv).2 h0,
      mul_le_mul_of_nonneg_left hv2 (one_div_pos.mpr hh).le]
  · rw [newRadius, if_neg hmid.1.not_gt, if_neg hmid.2.not_gt]; rfl
  · intro _
    refine ⟨by dsimp [start, edge]; ring, rfl, ?_⟩
    rw [hq]
    apply kkt_of_corner hh
    · dsimp only [start]
      linarith
    · dsimp only [start]
      have h' : 1/h*h = 1 := by field_simp
      linarith
  · intro hn
    linarith [hmid.1]

theorem edge_min (_hb : 0 < b) (hs : b ≤ 1/64)
    (hh : 0 < h) (hlo : h ≤ y) (hy : y ≤ 5*h/4)
    {u v : ℝ} (hu : |u| ≤ h) (hv : |v| ≤ h) :
    1+b*(y^2+2*y*h)-h^2 ≤ model b h y (-1) u v := by
  have hy' : 0 < y := hh.trans_le hlo
  have hb' : b*y ≤ h/16 := by
    linarith [mul_le_mul_of_nonneg_right hs hy'.le]
  rw [model]
  by_cases hneg : v ≤ -3*h/4
  · have hs' : (y+v)^2 ≤ (h/2)^2 :=
      pow_le_pow_left₀ (by linarith [(abs_le.mp hv).1]) (by linarith) 2
    have hyy : b*(y^2+2*y*h) ≤ h^2/4 := by
      have he := mul_le_mul hb' (show y+2*h ≤ 4*h by linarith)
        (by positivity) (by positivity)
      linarith only [he]
    have he := le_max_left (1+(h+u)-(y^2+2*y*v))
      (1-(h+u)+(1+2*b)*(y^2+2*y*v))
    unfold val
    linarith only [hs', hyy, he, (abs_le.mp hu).1, sq_nonneg h]
  · have hq := mul_nonneg (sub_nonneg.mpr (abs_le.mp hv).2)
      (show 0 ≤ h+v-2*b*y by linarith)
    linarith only [hq, value_average b (h+u) (y^2+2*y*v)]

theorem edge_step (hb : 0 < b) (hs : b ≤ 1/64) (hh : 0 < h) (ht : h ≤ 1/512)
    (hlo : h ≤ y) (hy : y ≤ 5*h/4) :
    Step b (edge b h y) ((initialPhase h y).stage b) := by
  have h0 := hh.trans_le hlo
  have hl := small_shift hb hs hh ht h0.le (show y ≤ 2*h by linarith)
  have he : h + (edge b h y).u = (1+b)*(y^2+2*y*h) := by dsimp [edge]; ring
  have hu : |(edge b h y).u| ≤ h := by
    rw [abs_le]
    dsimp [edge]
    constructor <;> linarith [show 0 < (1+b)*(y^2+2*y*h) by positivity]
  have hg : val b h (y^2) = 1+h-y^2 := by
    apply value_first
    linarith [show 0 < (1+b)*(2*y*h) by positivity]
  have hm : model b h y (-1) (edge b h y).u h = 1+b*(y^2+2*y*h)-h^2 := by
    rw [model, value_tie he]
    ring
  have hp : (edge b h y).pred b = h-(1+b)*y^2-2*b*y*h+h^2 := by
    change val b h (y^2) - model b h y (coeff b first) (edge b h y).u h = _
    rw [hg, coeff_first, hm]
    ring
  have ha : (edge b h y).actual b = (edge b h y).pred b - (2+2*b)*h^2 := by
    change val b h (y^2) - val b (h+(edge b h y).u) ((y+h)^2) = _
    have hc : h + (edge b h y).u ≤ (1+b)*(y+h)^2 := by
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg h]
    rw [value_second hc, hg, he, hp]
    ring
  have hp' : 4*((2+2*b)*h^2) < (edge b h y).pred b := by
    have he₁ : (1+b)*y^2 ≤ 2*(2*h)^2 := by gcongr <;> linarith
    have he₂ : 2*b*y*h ≤ 2*1*(2*h)*h := by gcongr <;> linarith
    have he₃ : (2+2*b)*h^2 ≤ 4*h^2 := by gcongr; linarith
    rw [hp]
    linarith only [he₁, he₂, he₃, mul_le_mul_of_nonneg_left ht hh.le, hh]
  have hpp := lt_trans (show 0 < 4*((2+2*b)*h^2) by positivity) hp'
  have hhg : 3/4 < (edge b h y).ratio b := by
    rw [Stage.ratio, lt_div_iff₀ hpp, ha]
    linarith
  refine ⟨hh, hu, abs_of_pos hh, ?_, hpp, ?_, ?_, ?_⟩
  · intro u v hu' hv'
    change model b h y (coeff b first) (edge b h y).u h ≤ model b h y (coeff b first) u v
    rw [coeff_first, hm]
    exact edge_min hb hs hh hlo hy hu' hv'
  · rw [newRadius, if_neg (by linarith : ¬(edge b h y).ratio b < 1/4), if_pos hhg]; rfl
  · intro _
    refine ⟨?_, rfl, ?_⟩
    · dsimp [Phase.stage, edge, initialPhase]
      ring
    · change KKT b h y (coeff b first) h (edge b h y).u h half
      rw [coeff_first]
      apply kkt_of_tie hh hu (abs_of_pos hh) he
      apply mul_nonpos_of_nonpos_of_nonneg _ hh.le
      linarith only [mul_le_mul_of_nonneg_right hs h0.le, hy, hh]
  · intro hn
    linarith

theorem initial_valid (_hb : 0 < b) (hs : b ≤ 1/64) (hh : 0 < h) (ht : h ≤ 1/512)
    (hlo : h ≤ y) (hy : y ≤ 5*h/4) : (initialPhase h y).Valid b := by
  refine ⟨by dsimp [initialPhase]; positivity, by dsimp [initialPhase]; linarith,
    ?_, .inl ⟨rfl, by dsimp [initialPhase]; linarith⟩⟩
  dsimp [initialPhase]
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ y+h by linarith)]

end SunYuan1410
