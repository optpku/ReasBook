/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_10.Stage

/-! # Radius updates after the first two steps

Write `b = ε/2`. Once the two affine branches tie, the previous multiplier
is (1/2,1/2). In the next subproblem the vertical step is -r. The horizontal
coordinate is determined by the tie. The gap `(1+b)y²-x` is encoded as
`(1+b)k r²`. Rejection or acceptance with a smaller, equal or larger radius
gives exactly four possible values of k.
-/

noncomputable section

namespace SunYuan1410

structure Phase where
  y : ℝ
  r : ℝ
  k : ℝ

namespace Phase

def stage (z : Phase) (b : ℝ) : Stage where
  x := (1+b)*(z.y^2-z.k*z.r^2)
  y := z.y
  r := z.r
  w := half
  u := (1+b)*(z.k*z.r^2-2*z.y*z.r)
  v := -z.r

/-- Predicted decrease divided by the current radius. -/
def gain (z : Phase) (b : ℝ) := (1+b)*z.k*z.r + b*(2*z.y-z.r)

def ratio (z : Phase) (b : ℝ) := (z.gain b - (1+b)*z.r) / z.gain b

def next (z : Phase) (b : ℝ) : Phase :=
  if z.ratio b ≤ 0 then ⟨z.y, z.r/4, 4⟩
  else if z.ratio b < 1/4 then ⟨z.y-z.r, z.r/4, 16⟩
  else if 3/4 < z.ratio b then ⟨z.y-z.r, 2*z.r, 1/4⟩
  else ⟨z.y-z.r, z.r, 1⟩

structure Valid (z : Phase) (b : ℝ) : Prop where
  pos : 0 < z.r
  small : z.y ≤ 1/64
  size : b*z.y ≤ 16*z.r
  cases : (z.k = 1/4 ∧ z.r ≤ z.y) ∨
    ((z.k = 1 ∨ z.k = 4 ∨ z.k = 16) ∧ 4*z.r ≤ z.y)

variable {z : Phase} {b : ℝ}

theorem Valid.radius (h : z.Valid b) : z.r ≤ z.y := by
  rcases h.cases with h' | h'
  · exact h'.2
  · linarith [h'.2, h.pos]

theorem Valid.lower (h : z.Valid b) : 1/4 ≤ z.k := by
  rcases h.cases with ⟨e, -⟩ | ⟨e | e | e, -⟩ <;> rw [e] <;> norm_num

theorem Valid.upper (h : z.Valid b) : z.k ≤ 16 := by
  rcases h.cases with ⟨e, -⟩ | ⟨e | e | e, -⟩ <;> rw [e] <;> norm_num

theorem Valid.gain_pos (h : z.Valid b) (hb : 0 < b) : 0 < z.gain b := by
  have hk : 0 < z.k := by linarith [h.lower]
  have hr := h.pos
  have hy : 0 < 2*z.y-z.r := by linarith [h.radius]
  unfold gain
  positivity

theorem Valid.reject (h : z.Valid b) (hb : 0 < b) (ht : z.ratio b ≤ 0) :
    z.k = 1/4 := by
  have hu := (div_le_iff₀ (h.gain_pos hb)).mp ht
  rcases h.cases with h' | ⟨hk, hy⟩
  · exact h'.1
  have hx : 0 < b * (2*z.y-z.r) := mul_pos hb (by linarith [h.pos])
  unfold gain at hu
  have ha : 0 < (1+b)*z.r := mul_pos (by linarith) h.pos
  rcases hk with e | e | e <;> rw [e] at hu <;> linarith

theorem Valid.accept (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64)
    (ht : 0 < z.ratio b) : 4*z.r ≤ z.y := by
  rcases h.cases with ⟨hk, hy⟩ | ⟨-, hy⟩
  · have hu := (lt_div_iff₀ (h.gain_pos hb)).mp ht
    unfold gain at hu
    rw [hk] at hu
    have h1 := mul_le_mul_of_nonneg_right hs (h.pos.le.trans hy)
    linarith only [hu, h1, h.pos, mul_pos hb h.pos]
  · exact hy

theorem Valid.medium (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64)
    (ht : 1/4 ≤ z.ratio b) (hu : z.ratio b ≤ 3/4) : 5*z.r ≤ z.y := by
  have hl := (le_div_iff₀ (h.gain_pos hb)).mp ht
  have hh := (div_le_iff₀ (h.gain_pos hb)).mp hu
  unfold gain at hl hh
  have h₁ := mul_le_mul_of_nonneg_right hs (h.pos.le.trans h.radius)
  have h₂ := mul_pos hb h.pos
  have h₃ : 0 < b*(2*z.y-z.r) := mul_pos hb (by linarith [h.pos, h.radius])
  rcases h.cases with ⟨e, -⟩ | ⟨e | e | e, -⟩ <;>
    rw [e] at hl hh <;> linarith only [hl, hh, h₁, h₂, h₃, h.pos]

theorem Valid.scale (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64)
    (hu : z.ratio b ≤ 3/4) : b*z.y ≤ 4*z.r := by
  have hh := (div_le_iff₀ (h.gain_pos hb)).mp hu
  unfold gain at hh
  have hk : 0 < z.k := by linarith [h.lower]
  linarith only [hh, mul_pos (mul_pos (show 0 < 1+b by linarith) hk) h.pos,
    mul_le_mul_of_nonneg_right hs h.pos.le, h.pos]

theorem Valid.next_valid (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64) :
    (z.next b).Valid b := by
  have hr := h.pos
  have ht := h.small
  have hp := mul_pos hb hr
  unfold next
  split
  next he =>
    have hc := h.scale hb hs (he.trans (by norm_num))
    refine ⟨by dsimp; positivity, ht, by dsimp; linarith, .inr ⟨.inr (.inl rfl), ?_⟩⟩
    dsimp
    linarith [h.radius]
  next he =>
    have hv := h.accept hb hs (not_le.mp he)
    split
    next ha =>
      have hc := h.scale hb hs (ha.le.trans (by norm_num))
      refine ⟨by dsimp; positivity, by dsimp; linarith, by dsimp; linarith,
        .inr ⟨.inr (.inr rfl), ?_⟩⟩
      dsimp
      linarith
    next ha =>
      split
      next hhi =>
        refine ⟨by dsimp; positivity, by dsimp; linarith, by dsimp; linarith [h.size],
          .inl ⟨rfl, ?_⟩⟩
        dsimp
        linarith
      next hlo =>
        refine ⟨hr, by dsimp; linarith, by dsimp; linarith [h.size], .inr ⟨.inl rfl, ?_⟩⟩
        dsimp
        linarith [h.medium hb hs (not_lt.mp ha) (not_lt.mp hlo)]

theorem Valid.next_bounds (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64) :
    z.y/2 ≤ (z.next b).y ∧ (z.next b).y ≤ z.y := by
  unfold next
  split
  next => exact ⟨by dsimp; linarith [h.radius, h.pos], le_rfl⟩
  next he =>
    have hv := h.accept hb hs (not_le.mp he)
    split_ifs <;> dsimp <;> constructor <;> linarith [h.pos]

theorem Valid.pay (h : z.Valid b) (ht : 0 < z.ratio b) :
    (z.next b).y ≤ (1-b/16)*z.y := by
  unfold next
  rw [if_neg ht.not_ge]
  split_ifs <;> dsimp <;> linarith [h.size]

/-- A rejection quarters the radius, so the next ratio is positive. -/
theorem Valid.every_two (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64) :
    ((z.next b).next b).y ≤ (1-b/16)*z.y := by
  have h' := h.next_valid hb hs
  by_cases ht : 0 < z.ratio b
  · exact (h'.next_bounds hb hs).2.trans (h.pay ht)
  have hp : 0 < (z.next b).ratio b := by
    by_contra! hn
    have hk := h'.reject hb hn
    simp [next, not_lt.mp ht] at hk
    norm_num at hk
  exact (h'.pay hp).trans
    (mul_le_mul_of_nonneg_left (h.next_bounds hb hs).2 (by linarith))

end Phase
end SunYuan1410
