/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_3_1.ch6_sec6_3_1_one_periodic_extension
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_3_4.ch6_sec6_3_4_example_6_37

-- Semantic recall note: no deferred Lean semantic-search tool such as `lean_leansearch` was
-- available in this runner, so this file follows local repository precedent for explicit
-- piecewise definitions together with a companion periodicity statement.

section Example623

private noncomputable def example_6_23_pi1_on_unit_interval
    (t f : ℝ) : ℝ → ℝ :=
  fun u ↦
    if _ : u ≤ 1 - f then
      u / (1 - f)
    else if _ : u ≤ 1 - f + (t / 2) / (1 - f + t) then
      (1 - u + t - f) / t
    else if _ : u ≤ 1 - (t / 2) / (1 - f + t) then
      (u - 1 / 2) / (1 - f)
    else
      (1 - u) / t

/-- Example 6.23 (1). For parameters `0 < t < f < 1`, this is the function `π₁` defined by the
displayed piecewise formula on `[0, 1]` and extended to all real arguments by period `1`. -/
noncomputable def example_6_23_pi1
    (t f : ℝ) : ℝ → ℝ :=
  onePeriodicExtension (example_6_23_pi1_on_unit_interval t f)

/-- Unfolding formula for `example_6_23_pi1`: the source piecewise expression is evaluated at
`Int.fract r` to produce the `1`-periodic extension. -/
theorem example_6_23_pi1_apply (t f r : ℝ) :
    example_6_23_pi1 t f r =
      if Int.fract r ≤ 1 - f then
        Int.fract r / (1 - f)
      else if Int.fract r ≤ 1 - f + (t / 2) / (1 - f + t) then
        (1 - Int.fract r + t - f) / t
      else if Int.fract r ≤ 1 - (t / 2) / (1 - f + t) then
        (Int.fract r - 1 / 2) / (1 - f)
      else
        (1 - Int.fract r) / t :=
  rfl

/-- On the fundamental interval `[0, 1)`, `example_6_23_pi1` agrees with the displayed source
formula. -/
theorem example_6_23_pi1_eq_on_Ico (t f u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    example_6_23_pi1 t f u =
      if u ≤ 1 - f then
        u / (1 - f)
      else if u ≤ 1 - f + (t / 2) / (1 - f + t) then
        (1 - u + t - f) / t
      else if u ≤ 1 - (t / 2) / (1 - f + t) then
        (u - 1 / 2) / (1 - f)
      else
        (1 - u) / t := by
  simpa [example_6_23_pi1, example_6_23_pi1_on_unit_interval] using
    onePeriodicExtension_eq_on_Ico (φ := example_6_23_pi1_on_unit_interval t f) hu0 hu1

/-- The function `example_6_23_pi1` has period `1`, matching the source's extension by
periodicity. -/
theorem example_6_23_pi1_periodic
    (t f : ℝ) :
    Function.Periodic (example_6_23_pi1 t f) 1 :=
  onePeriodicExtension_periodic _

private noncomputable def example_6_23_pi2_on_unit_interval
    (t f : ℝ) : ℝ → ℝ :=
  fun u ↦
    if _ : u ≤ 1 - f then
      u / (1 - f)
    else if _ : u ≤ 1 - f + t / (2 - f + t) then
      (1 - u + t - f) / t
    else if _ : u ≤ 1 - t / (2 - f + t) then
      u / (2 - f)
    else
      (1 - u) / t

/-- Example 6.23 (2). For parameters `0 < t < f < 1`, this is the function `π₂` defined by the
displayed piecewise formula on `[0, 1]` and extended to all real arguments by period `1`. -/
noncomputable def example_6_23_pi2
    (t f : ℝ) : ℝ → ℝ :=
  onePeriodicExtension (example_6_23_pi2_on_unit_interval t f)

/-- Unfolding formula for `example_6_23_pi2`: the source piecewise expression is evaluated at
`Int.fract r` to produce the `1`-periodic extension. -/
theorem example_6_23_pi2_apply (t f r : ℝ) :
    example_6_23_pi2 t f r =
      if Int.fract r ≤ 1 - f then
        Int.fract r / (1 - f)
      else if Int.fract r ≤ 1 - f + t / (2 - f + t) then
        (1 - Int.fract r + t - f) / t
      else if Int.fract r ≤ 1 - t / (2 - f + t) then
        Int.fract r / (2 - f)
      else
        (1 - Int.fract r) / t :=
  rfl

/-- On the fundamental interval `[0, 1)`, `example_6_23_pi2` agrees with the displayed source
formula. -/
theorem example_6_23_pi2_eq_on_Ico (t f u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    example_6_23_pi2 t f u =
      if u ≤ 1 - f then
        u / (1 - f)
      else if u ≤ 1 - f + t / (2 - f + t) then
        (1 - u + t - f) / t
      else if u ≤ 1 - t / (2 - f + t) then
        u / (2 - f)
      else
        (1 - u) / t := by
  simpa [example_6_23_pi2, example_6_23_pi2_on_unit_interval] using
    onePeriodicExtension_eq_on_Ico (φ := example_6_23_pi2_on_unit_interval t f) hu0 hu1

/-- The function `example_6_23_pi2` has period `1`, matching the source's extension by
periodicity. -/
theorem example_6_23_pi2_periodic
    (t f : ℝ) :
    Function.Periodic (example_6_23_pi2 t f) 1 :=
  onePeriodicExtension_periodic _

end Example623

namespace Fig68
noncomputable section

/-- Write q(u) = u+tπ(u) on [0,1]. The two descending pieces of π
become horizontal. The middle rising piece has slope C. -/
def q (a t d L C u : ℝ) :=
  if u ≤ a then L*u else if u ≤ a+d then a+t
  else if u ≤ 1-d then a+t+C*(u-(a+d)) else 1

structure Shape (a t d L C : ℝ) : Prop where
  ha : 0 < a
  ht : 0 < t
  gap : a+t < 1
  hd : 0 < d
  dt : d ≤ t
  width : a+d ≤ 1-d
  high : 1 ≤ C
  slope : C ≤ L
  first : L*a = a+t
  last : C*((1-d)-(a+d)) = 1-(a+t)
  mid : 1 ≤ 2*(a+t) ∨ C*(a+d) = a+t

variable {a t d L C x y : ℝ}
namespace Shape
variable (h : Shape a t d L C)
include h

lemma right (ax : a ≤ x) (xk : x ≤ 1-d) :
    a+t ≤ q a t d L C x ∧ a+t+C*(x-(a+d)) ≤ q a t d L C x ∧
      q a t d L C x ≤ a+t+C*(x-a) := by
  have := h.hd
  have hc := h.high
  have first := h.first
  unfold q
  split_ifs with e
  · rw [e.antisymm ax,first]
    refine ⟨le_rfl,?_,?_⟩ <;> nlinarith
  all_goals refine ⟨?_,?_,?_⟩ <;> nlinarith

lemma ends (xk : 1-d ≤ x) : q a t d L C x = 1 := by
  have := h.width
  have hd := h.hd
  have last := h.last
  unfold q
  have wg : a+d < 1-d := lt_of_le_of_ne h.width (by
    intro e; rw [e,sub_self,mul_zero] at last; linarith [h.gap])
  split_ifs <;> first | rfl | linarith | (rw [show x = 1-d by linarith,last]; ring)

lemma bounds (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ q a t d L C x ∧ q a t d L C x ≤ 1 ∧
    q a t d L C x ≤ L*x ∧ 1 - L*(1-x) ≤ q a t d L C x := by
  have hd := h.hd
  have dt := h.dt
  have gap := h.gap
  have last := h.last
  have first := h.first
  have hc := h.high
  have hl := h.slope
  have width := h.width
  have hcl : C*(1-d-(a+d)) ≤ L*(1-d-(a+d)) :=
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr width)
  have ha := h.ha
  unfold q
  split_ifs <;> refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

lemma upper (x : ℝ) : q a t d L C x ≤ a+t ∨ q a t d L C x ≤ a+t+C*(x-(a+d)) := by
  have c0 : 0 ≤ C := by linarith [h.high]
  unfold q
  split_ifs with e m k
  · left; exact (mul_le_mul_of_nonneg_left e (c0.trans h.slope)).trans h.first.le
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl
  right
  linarith [h.last,mul_le_mul_of_nonneg_left (not_le.mp k).le c0]

lemma rising (hx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ 1) :
    q a t d L C x ≤ q a t d L C y ∧
      q a t d L C y ≤ q a t d L C x + L*(y-x) := by
  have c0 : 0 ≤ C := by linarith [h.high]
  have ll := mul_le_mul_of_nonneg_right h.slope (sub_nonneg.mpr xy)
  have cc := mul_le_mul_of_nonneg_left xy c0
  have byx := h.bounds hx (xy.trans hy)
  have byy := h.bounds (hx.trans xy) hy
  by_cases xa : x ≤ a
  · rw [show q a t d L C x = L*x by simp [q,xa]]
    refine ⟨?_,by linarith [byy.2.2.1]⟩
    by_cases ya : y ≤ a
    · rw [show q a t d L C y = L*y by simp [q,ya]]
      exact mul_le_mul_of_nonneg_left xy (c0.trans h.slope)
    have low := (mul_le_mul_of_nonneg_left xa (c0.trans h.slope)).trans h.first.le
    by_cases yk : y ≤ 1-d
    · exact low.trans (h.right (by linarith) yk).1
    rw [h.ends (by linarith)]
    exact low.trans h.gap.le
  by_cases xk : 1-d ≤ x
  · rw [h.ends xk,h.ends (xk.trans xy)]
    constructor <;> linarith
  obtain ⟨u,v,-⟩ := h.right (le_of_not_ge xa) (le_of_not_ge xk)
  constructor
  · by_cases yk : 1-d ≤ y
    · rw [h.ends yk]; exact byx.2.1
    obtain ⟨p,r,-⟩ := h.right ((le_of_not_ge xa).trans xy) (le_of_not_ge yk)
    rcases h.upper x with l|l <;> linarith
  rcases h.upper y with l|l <;> linarith

lemma add_low (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    q a t d L C (x+y) ≤ q a t d L C x + q a t d L C y := by
  by_cases xa : x ≤ a
  · rw [show q a t d L C x = L*x by simp [q,xa]]
    linarith [(h.rising hy (by linarith : y ≤ x+y) hs).2]
  by_cases ya : y ≤ a
  · rw [show q a t d L C y = L*y by simp [q,ya]]
    linarith [(h.rising hx (by linarith : x ≤ x+y) hs).2]
  have l := h.hd
  have w := (h.bounds (add_nonneg hx hy) hs).2.1
  by_cases xk : 1-d ≤ x
  · rw [h.ends xk]; linarith [(h.bounds hy (by linarith)).1]
  by_cases yk : 1-d ≤ y
  · rw [h.ends yk]; linarith [(h.bounds hx (by linarith)).1]
  obtain ⟨p,r,-⟩ := h.right (le_of_not_ge xa) (le_of_not_ge xk)
  obtain ⟨s,v,-⟩ := h.right (le_of_not_ge ya) (le_of_not_ge yk)
  rcases h.mid with e|e
  · linarith
  rcases h.upper (x+y) with i|i <;> linarith [h.ht,h.ha]

lemma add_high (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hs : 1 ≤ x+y) :
    1+q a t d L C (x+y-1) ≤ q a t d L C x + q a t d L C y := by
  have rx := h.rising (sub_nonneg.mpr hs) (by linarith : x+y-1 ≤ x) hx1
  have ry := h.rising (sub_nonneg.mpr hs) (by linarith : x+y-1 ≤ y) hy1
  by_cases xk : 1-d ≤ x
  · rw [h.ends xk]; linarith [ry.1]
  by_cases yk : 1-d ≤ y
  · rw [h.ends yk]; linarith [rx.1]
  have w := (h.bounds (sub_nonneg.mpr hs) (by linarith)).2.2.1
  by_cases xa : x ≤ a
  · rw [show q a t d L C x = L*x by simp [q,xa]]
    linarith [(h.bounds hy hy1).2.2.2]
  by_cases ya : y ≤ a
  · rw [show q a t d L C y = L*y by simp [q,ya]]
    linarith [(h.bounds hx hx1).2.2.2]
  have u := (h.right (le_of_not_ge xa) (le_of_not_ge xk)).2.1
  have v := (h.right (le_of_not_ge ya) (le_of_not_ge yk)).2.1
  by_cases z : x+y-1 ≤ a
  · linarith [h.last,h.first,mul_le_mul_of_nonneg_right h.slope (sub_nonneg.mpr z)]
  linarith [h.last,(h.right (le_of_not_ge z) (by linarith)).2.2]

lemma reflect (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x < 1) (hy1 : y < 1)
    (hs : a = x+y ∨ a = x+y-1) :
    q a t d L C x + q a t d L C y = x+y+t := by
  have width := h.width
  have first := h.first
  have last := h.last
  rcases hs with s|s
  · simp only [q,if_pos (show x ≤ a by linarith),if_pos (show y ≤ a by linarith)]
    rw [← mul_add,← s,first]
  by_cases l : x ≤ a+d
  · rw [h.ends (by linarith : 1-d ≤ y)]
    rw [q,if_neg (by linarith),if_pos l]; linarith
  by_cases r : y ≤ a+d
  · rw [h.ends (by linarith : 1-d ≤ x)]
    rw [q,if_neg (by linarith),if_pos r]; linarith
  unfold q
  split_ifs <;> linarith [congrArg (C * ·) s]

end Shape
end
end Fig68

namespace Fig68
noncomputable section
lemma carry (r t : ℝ) :
    Int.fract (r+t) = Int.fract r + Int.fract t ∨
    Int.fract (r+t) = Int.fract r + Int.fract t - 1 := by
  obtain ⟨z,h⟩ := Int.fract_add r t
  have a : (-1 : ℤ) ≤ z := by
    exact_mod_cast (show (-1 : ℝ) ≤ (z : ℝ) by linarith [Int.fract_add_fract_le r t])
  have b : z ≤ 0 := by
    exact_mod_cast (show (z : ℝ) ≤ 0 by linarith [Int.fract_add_le r t])
  rcases (show z = 0 ∨ z = -1 by omega) with rfl|rfl
  · left; norm_num at h; linarith
  · right; norm_num at h; linarith
variable {a t d L C f : ℝ}

lemma Shape.minimal (h : Shape a t d L C) (ha : a = 1-f)
    (π : ℝ → ℝ) (eq : ∀ r, Int.fract r + t*π r = q a t d L C (Int.fract r)) :
    pure_integer_minimal_valid_function_on_R f π := by
  have tpos := h.ht
  change pure_integer_minimal_valid_function (fun _ : Fin 1 => f) (fun r => π (r 0))
  refine pure_integer_minimal_valid_function_of_zero_subadditive_periodic_symmetry ?_ ?_ ?_ ?_ ?_
  · intro r
    apply nonneg_of_mul_nonneg_right _ tpos
    linarith [(h.bounds (Int.fract_nonneg (r 0)) (Int.fract_lt_one _).le).1,eq (r 0)]
  · have e := eq 0
    simp [q,h.ha.le,tpos.ne'] at e
    exact e
  · intro r s
    change π (r 0 + s 0) ≤ π (r 0) + π (s 0)
    apply (mul_le_mul_iff_right₀ tpos).mp
    have e := eq (r 0 + s 0)
    have hr := eq (r 0)
    have hs := eq (s 0)
    have u := Int.fract_nonneg (r 0)
    have v := Int.fract_nonneg (s 0)
    rcases carry (r 0) (s 0) with c|c <;> rw [c] at e
    · linarith [h.add_low u v (by linarith [Int.fract_lt_one (r 0 + s 0)])]
    linarith [h.add_high u v (Int.fract_lt_one _).le (Int.fract_lt_one _).le
      (by linarith [Int.fract_nonneg (r 0+s 0)])]
  · intro r z
    symm
    change π (r 0 + (z 0 : ℝ)) = π (r 0)
    have e := eq (r 0 + (z 0 : ℝ))
    rw [Int.fract_add_intCast] at e
    exact mul_left_cancel₀ tpos.ne' (add_left_cancel (e.trans (eq _).symm))
  intro r
  change π (r 0) + π (-f-r 0) = 1
  have e := carry (r 0) (-f-r 0)
  rw [show r 0 + (-f-r 0) = -f by ring,← Int.fract_add_one,
    show -f+1 = a by linarith,Int.fract_eq_self.mpr ⟨h.ha.le,by linarith [h.gap]⟩] at e
  have v := h.reflect (Int.fract_nonneg _) (Int.fract_nonneg _)
    (Int.fract_lt_one _) (Int.fract_lt_one _) e
  apply mul_left_cancel₀ tpos.ne'
  linarith [eq (r 0),eq (-f-r 0)]

lemma shape_one (ht : 0 < t) (hf : t < f) (hf1 : f < 1) (small : f ≤ 1/2+t) :
    Shape (1-f) t ((t/2)/(1-f+t)) ((1-f+t)/(1-f)) ((1-f+t)/(1-f)) := by
  have ha : 0 < 1-f := by linarith
  have hp := add_pos ha ht
  have hd : (t/2)/(1-f+t) ≤ t := by
    apply (div_le_iff₀ hp).mpr; nlinarith
  refine ⟨ha,ht,by linarith,by positivity,hd,?_,?_,le_rfl,?_,?_,Or.inl (by linarith)⟩
  · have hw : t/(1-f+t) < f := by
      apply (div_lt_iff₀ hp).mpr
      nlinarith [mul_pos (sub_pos.mpr hf) ha]
    linarith [show (t/2)/(1-f+t) = (t/(1-f+t))/2 by ring]
  · exact (one_le_div ha).mpr (by linarith)
  · field_simp
  field_simp
  ring

lemma shape_two (ht : 0 < t) (hf : t < f) (hf1 : f < 1) :
    Shape (1-f) t (t/(2-f+t)) ((1-f+t)/(1-f)) ((2-f+t)/(2-f)) := by
  have ha : 0 < 1-f := by linarith
  have hb : 0 < 2-f := by linarith
  have hp := add_pos hb ht
  refine ⟨ha,ht,by linarith,by positivity,?_,?_,?_,?_,?_,?_,Or.inr ?_⟩
  · apply (div_le_iff₀ hp).mpr; nlinarith
  · have hw : (2*t)/(2-f+t) < f := by
      apply (div_lt_iff₀ hp).mpr
      nlinarith [mul_pos (sub_pos.mpr hf) hb]
    linarith [show (2*t)/(2-f+t) = 2*(t/(2-f+t)) by ring]
  · exact (one_le_div hb).mpr (by linarith)
  · apply (div_le_div_iff₀ hb ha).mpr; nlinarith
  · field_simp
  · field_simp; ring
  field_simp
  ring

theorem pi1_minimal (ht : 0 < t) (hf : t < f) (hf1 : f < 1) (small : f ≤ 1/2+t) :
    pure_integer_minimal_valid_function_on_R f (example_6_23_pi1 t f) := by
  apply (shape_one ht hf hf1 small).minimal rfl
  intro r
  have ha : 0 < 1-f := by linarith
  rw [example_6_23_pi1_apply,q]
  split_ifs <;> field_simp <;> ring

theorem pi2_minimal (ht : 0 < t) (hf : t < f) (hf1 : f < 1) :
    pure_integer_minimal_valid_function_on_R f (example_6_23_pi2 t f) := by
  apply (shape_two ht hf hf1).minimal rfl
  intro r
  have ha : 0 < 1-f := by linarith
  have hb : 0 < 2-f := by linarith
  rw [example_6_23_pi2_apply,q]
  split_ifs <;> field_simp <;> ring

theorem pi1_negative (ht : 0 < t) (large : 1/2+t < f) (hf1 : f < 1) :
    example_6_23_pi1 t f (1-f+(t/2)/(1-f+t)) < 0 := by
  have ha : 0 < 1-f := by linarith
  have hp := add_pos ha ht
  have hd : 0 < (t/2)/(1-f+t) := by positivity
  have hi : (t/2)/(1-f+t) < 1/2 := by apply (div_lt_iff₀ hp).mpr; linarith
  have hgt : t < (t/2)/(1-f+t) := by apply (lt_div_iff₀ hp).mpr; nlinarith
  rw [example_6_23_pi1_eq_on_Ico t f _ (by linarith) (by linarith),
    if_neg (by linarith),if_pos le_rfl]
  exact div_neg_of_neg_of_pos (by linarith) ht

theorem pi1_minimal_iff (ht : 0 < t) (hf : t < f) (hf1 : f < 1) :
    pure_integer_minimal_valid_function_on_R f (example_6_23_pi1 t f) ↔ f ≤ 1/2+t := by
  refine ⟨fun h => le_of_not_gt fun l => ?_,pi1_minimal ht hf hf1⟩
  exact (pi1_negative ht l hf1).not_ge (h.nonneg (fun _ => 1-f+(t/2)/(1-f+t)))

theorem all_three (ht : 0 < t) (hf : t < f) (hf1 : f < 1) :
    (pure_integer_minimal_valid_function_on_R f (example_6_37_bar_pi f) ∧
      pure_integer_minimal_valid_function_on_R f (example_6_23_pi1 t f) ∧
      pure_integer_minimal_valid_function_on_R f (example_6_23_pi2 t f)) ↔ f ≤ 1/2+t :=
  ⟨fun h => (pi1_minimal_iff ht hf hf1).mp h.2.1,fun e =>
    ⟨example_6_37_bar_pi_is_minimal_valid_pure_integer_function (ht.trans hf) hf1,
      pi1_minimal ht hf hf1 e,pi2_minimal ht hf hf1⟩⟩
end
end Fig68

namespace Fig68
variable {t f : ℝ}
theorem pi1_not_valid (ht : 0 < t) (large : 1/2+t < f) (hf1 : f < 1) :
    ¬ pure_integer_valid_function_on_R f (example_6_23_pi1 t f) := by
  intro h
  exact (pi1_negative ht large hf1).not_ge (h.nonneg (fun _ => 1-f+(t/2)/(1-f+t)))

theorem pi1_not_extreme (ht : 0 < t) (large : 1/2+t < f) (hf1 : f < 1) :
    ¬ pure_integer_extreme_valid_function_on_R f (example_6_23_pi1 t f) :=
  fun h => pi1_not_valid ht large hf1 ⟨h.nonneg,h.one_le_sum⟩

theorem concrete_failure :
    example_6_23_pi1 (3/10) (9/10) (19/40) = -1/4 ∧
    ¬ pure_integer_valid_function_on_R (9/10) (example_6_23_pi1 (3/10) (9/10)) := by
  refine ⟨?_,pi1_not_valid (by norm_num) (by norm_num) (by norm_num)⟩
  rw [example_6_23_pi1_eq_on_Ico _ _ _ (by norm_num) (by norm_num)]
  norm_num

theorem pi2_bound (ht : 0 < t) (hf : t < f) (hf1 : f < 1) (r : ℝ) :
    example_6_23_pi2 t f r ≤ max (r/(1-f)) (-r/t) := by
  have ha : 0 < 1-f := by linarith
  have hb : 0 < 2-f := by linarith
  have eq : Int.fract r + t * example_6_23_pi2 t f r =
      q (1-f) t (t/(2-f+t)) ((1-f+t)/(1-f)) ((2-f+t)/(2-f)) (Int.fract r) := by
    rw [example_6_23_pi2_apply,q]
    split_ifs <;> field_simp <;> ring
  have h := (shape_two ht hf hf1).bounds (Int.fract_nonneg r) (Int.fract_lt_one _).le
  rw [← eq] at h
  by_cases hr : 0 ≤ r
  · apply le_max_of_le_left
    have hfr : Int.fract r ≤ r := by
      rw [Int.fract]
      exact sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr hr)
    refine le_trans ?_ (div_le_div_of_nonneg_right hfr ha.le)
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith [h.2.2.1,show (1-f+t)/(1-f)*Int.fract r =
      Int.fract r + t*(Int.fract r/(1-f)) by field_simp]
  apply le_max_of_le_right
  have hfloor : (⌊r⌋ : ℝ) ≤ -1 := by
    have z : ⌊r⌋ < 0 := Int.floor_lt.mpr (by simpa using lt_of_not_ge hr)
    exact_mod_cast (show ⌊r⌋ ≤ -1 by omega)
  apply (le_div_iff₀ ht).mpr
  linarith [h.2.1,Int.fract_add_floor r]
end Fig68

theorem example_6_23_minimal_iff {t f : ℝ} (ht : 0 < t) (hf : t < f) (hf1 : f < 1) :
    (pure_integer_minimal_valid_function_on_R f (gomory_integer_function f) ∧
      pure_integer_minimal_valid_function_on_R f (example_6_23_pi1 t f) ∧
      pure_integer_minimal_valid_function_on_R f (example_6_23_pi2 t f)) ↔ f ≤ 1/2+t := by
  rw [← (example_6_37_eq_gomory (ht.trans hf) hf1).2]
  exact Fig68.all_three ht hf hf1

/-- Direct violation of the cut itself, independent of the sign convention
in the definition of validity. The shifted balance is 18. -/
theorem Fig68.violating_assignment :
    let x := Finsupp.single (fun _ : Fin 1 => (19/40 : ℝ)) (36 : ℤ)
    x ∈ pure_integer_feasible_set (fun _ => 9/10) ∧
      x.sum (fun r n => example_6_23_pi1 (3/10) (9/10) (r 0) * (n : ℝ)) = -9 := by
  classical
  intro x
  refine ⟨mem_pure_integer_feasible_set_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro s
    simp only [x,Finsupp.single_apply]
    split <;> norm_num
  · refine mem_integerVectors_iff.mpr ⟨fun _ => 18,?_⟩
    funext i
    norm_num [pure_integer_balance,x]
  simp [x,Fig68.concrete_failure.1]
  norm_num
