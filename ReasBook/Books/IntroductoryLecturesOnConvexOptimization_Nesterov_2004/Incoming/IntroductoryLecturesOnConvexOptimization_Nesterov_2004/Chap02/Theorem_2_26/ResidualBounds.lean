/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_26.ResidualModel

/-! # Certified enclosures for the scalar recurrence -/

noncomputable section
namespace TypeIResidual

open scoped Gradient MinGradientNormAlongIterates

def T (n : ℕ) := 1 / A n

lemma t_min (n : ℕ) : 1 ≤ T n :=
  (one_le_div (alpha_mem n).1).mpr (alpha_mem n).2.le

lemma t_pos (n : ℕ) : 0 < T n := zero_lt_one.trans_le (t_min n)

lemma t_mul (n : ℕ) : T n * A n = 1 := one_div_mul_cancel (alpha_mem n).1.ne'

lemma t_rec (n : ℕ) : (T n ^ 2 - T n) * Γ n = 1 := by
  have hu := (alpha_mem n).1
  rw [T]
  field_simp
  nlinarith only [alpha_eq n]

lemma t_first : T 0 ^ 2 - T 0 = 1/3 := by
  have h := t_rec 0
  rw [show Γ 0 = 3 by change 3 * ((1:NNReal) : ℝ) = (3:ℝ); norm_num] at h
  linarith

lemma t_next (n : ℕ) : T (n+1) ^ 2 - T (n+1) = T n ^ 2 := by
  apply mul_right_cancel₀ (show Γ (n+1) ≠ 0 by
    rw [gamma_next]
    exact pow_ne_zero 2 (alpha_mem n).1.ne')
  rw [t_rec, gamma_next, ← mul_pow, t_mul, one_pow]

lemma t_y (n : ℕ) : Y n * T n = V n + (T n - 1) * X n := by
  rw [y_eq]
  linear_combination (V n - X n) * t_mul n

lemma bound_t {lo t hi r : ℝ} (_hlo : 1 ≤ lo) (ht : 1 ≤ t) (hhi : 1 ≤ hi)
    (he : t^2-t = r) (ha : lo^2-lo ≤ r) (hb : r ≤ hi^2-hi) :
    lo ≤ t ∧ t ≤ hi := by
  constructor
  · by_contra! h
    nlinarith only [ha,he,mul_pos (sub_pos.mpr h) (show 0 < lo+t-1 by linarith)]
  · by_contra! h
    nlinarith only [hb,he,mul_pos (sub_pos.mpr h) (show 0 < t+hi-1 by linarith)]

lemma strip {a b t w : ℝ} (ht : a ≤ t ∧ t ≤ b) (d : ℝ)
    (h₁ : d * a ≤ w) (h₂ : d * b ≤ w) : d*t ≤ w := by
  rcases le_total d 0 with h | h
  · exact (mul_le_mul_of_nonpos_left ht.1 h).trans h₁
  · exact (mul_le_mul_of_nonneg_left ht.2 h).trans h₂

structure Cell where
  t : ℝ
  t' : ℝ
  x : ℝ
  x' : ℝ
  v : ℝ
  v' : ℝ
  y : ℝ
  y' : ℝ

def Cell.Ready (s : Cell) : Prop :=
  1 ≤ s.t ∧ 1 ≤ s.t' ∧
  (s.y - s.x) * s.t ≤ s.v - s.x ∧ (s.y - s.x) * s.t' ≤ s.v - s.x ∧
  (s.x' - s.y') * s.t ≤ s.x' - s.v' ∧ (s.x' - s.y') * s.t' ≤ s.x' - s.v'

structure Holds (n : ℕ) (s : Cell) : Prop where
  t : s.t ≤ T n ∧ T n ≤ s.t'
  x : s.x ≤ X n ∧ X n ≤ s.x'
  v : s.v ≤ V n ∧ V n ≤ s.v'
  y : s.y ≤ Y n ∧ Y n ≤ s.y'

lemma enclose {n : ℕ} {s : Cell} (h : s.Ready)
    (ht : s.t ≤ T n ∧ T n ≤ s.t') (hx : s.x ≤ X n ∧ X n ≤ s.x')
    (hv : s.v ≤ V n ∧ V n ≤ s.v') : Holds n s := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨ht,hx,hv,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (t_pos n)
    linarith only [t_y n, hv.1, mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr (t_min n)),
      strip ht _ h₁ h₂]
  · apply le_of_mul_le_mul_right _ (t_pos n)
    linarith only [t_y n, hv.2, mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr (t_min n)),
      strip ht _ h₃ h₄]

def Cell.Start (s : Cell) : Prop :=
  s.Ready ∧ s.t^2-s.t ≤ 1/3 ∧ 1/3 ≤ s.t'^2-s.t' ∧ s.x ≤ start ∧
  start ≤ s.x' ∧ s.v ≤ start ∧ start ≤ s.v'

lemma first {s : Cell} (h : s.Start) : Holds 0 s := by
  obtain ⟨hr,ha,hb,hx,hx',hv,hv'⟩ := h
  exact enclose hr (bound_t hr.1 (t_min 0) hr.2.1 t_first ha hb) ⟨hx,hx'⟩ ⟨hv,hv'⟩

def Cell.Next (s u : Cell) : Prop :=
  u.Ready ∧ u.t^2-u.t ≤ s.t^2 ∧ s.t'^2 ≤ u.t'^2-u.t' ∧ 1 ≤ s.t

variable {s u : Cell} {n : ℕ}

lemma Holds.next_t (h : Holds n s) (hr : s.Next u) :
    u.t ≤ T (n+1) ∧ T (n+1) ≤ u.t' := by
  obtain ⟨hu,h₁,h₂,hs⟩ := hr
  exact bound_t hu.1 (t_min _) hu.2.1 (t_next _)
    (h₁.trans (pow_le_pow_left₀ (by linarith only [hs]) h.t.1 _))
    ((pow_le_pow_left₀ (t_pos n).le h.t.2 _).trans h₂)

lemma F_high {x : ℝ} (hx : 1 ≤ x) : F x = x-1/2 := by
  rw [F,clip_pos hx]; ring

lemma F_low {x : ℝ} (hx : x ≤ -c) : F x = -c*x - c^2/2 := by
  rw [F,clip_neg hx]; ring

lemma F_mid {x : ℝ} (h : -c ≤ x) (h' : x ≤ 1) : F x = x^2/2 := by
  rw [F, clip, min_eq_left h', max_eq_right h]; ring

def Cell.Right (s : Cell) : Prop := 1 ≤ s.x ∧ 2 ≤ s.y ∧ s.y' - 1 < s.x

lemma Holds.right (h : Holds n s) (hr : s.Right) :
    ¬ F (X n) ≤ F (trial n) ∧ Y n ≥ 2 ∧ X (n+1) = Y n - 2 := by
  obtain ⟨hx,hy,hi⟩ := hr
  have hy' := hy.trans h.y.1
  have hx' := hx.trans h.x.1
  have ht : trial n = Y n - 1 := by rw [trial_eq, clip_pos (by linarith)]
  have ht' : 1 ≤ trial n := by linarith
  have hf : ¬ F (X n) ≤ F (trial n) := by
    rw [F_high hx', F_high ht']
    linarith only [hi,ht,h.x.1,h.y.2]
  refine ⟨hf,hy',?_⟩
  rw [x_next, if_neg hf, clip_pos ht', ht]
  ring

def Cell.MoveRight (s u : Cell) : Prop :=
  s.Next u ∧ s.Right ∧ u.x ≤ s.y - 2 ∧ s.y' - 2 ≤ u.x' ∧
  u.v ≤ s.v - s.t' ∧ s.v' - s.t ≤ u.v'

lemma Holds.moveRight (h : Holds n s) (hc : s.MoveRight u) : Holds (n+1) u := by
  obtain ⟨hr,hy,h₁,h₂,h₃,h₄⟩ := hc
  obtain ⟨_,h₅,h₆⟩ := h.right hy
  refine enclose hr.1 (h.next_t hr) ?_ ?_
  · rw [h₆]
    exact ⟨h₁.trans (sub_le_sub h.y.1 le_rfl), (sub_le_sub h.y.2 le_rfl).trans h₂⟩
  · rw [v_next, clip_pos (by linarith only [h₅]), ← T]
    exact ⟨h₃.trans (sub_le_sub h.v.1 h.t.2), (sub_le_sub h.v.2 h.t.1).trans h₄⟩

def Cell.Negative (s u : Cell) : Prop :=
  s.Next u ∧ s.y' + c ≤ -c ∧ u.v ≤ s.v + c*s.t ∧ s.v' + c*s.t' ≤ u.v'

lemma Holds.negative (h : Holds n s) (hc : s.Negative u) :
    trial n = Y n + c ∧ trial n ≤ -c ∧ Y n ≤ -c ∧
    (u.x ≤ X (n+1) ∧ X (n+1) ≤ u.x' → Holds (n+1) u) := by
  obtain ⟨hr,hy,h₁,h₂⟩ := hc
  have hc' : 0 ≤ c := by norm_num [c]
  have he : Y n ≤ -c := by linarith only [h.y.2,hy,hc']
  have ht : trial n = Y n + c := by rw [trial_eq, clip_neg he,sub_neg_eq_add]
  refine ⟨ht,by linarith only [ht,h.y.2,hy],he,fun hx => ?_⟩
  refine enclose hr.1 (h.next_t hr) hx ?_
  have hv : V (n+1) = V n + c*T n := by
    rw [v_next,clip_neg he,T]
    ring
  rw [hv]
  exact ⟨h₁.trans (add_le_add h.v.1 (mul_le_mul_of_nonneg_left h.t.1 hc')),
    (add_le_add h.v.2 (mul_le_mul_of_nonneg_left h.t.2 hc')).trans h₂⟩

def Cell.Cross (s u : Cell) : Prop :=
  s.Negative u ∧ 0 ≤ s.x ∧ s.x' ≤ 1 ∧
  -c*(s.y + c) - c^2/2 < s.x^2/2 ∧ u.x ≤ s.y + 2*c ∧ s.y' + 2*c ≤ u.x'

lemma Holds.cross (h : Holds n s) (hc : s.Cross u) : Holds (n+1) u := by
  obtain ⟨hr,h₁,h₂,h₃,h₄,h₅⟩ := hc
  obtain ⟨ht,ht',_,hu⟩ := h.negative hr
  have hy : -c ≤ X n := by linarith only [h.x.1,h₁,show 0 ≤ c by norm_num [c]]
  have hf : ¬ F (X n) ≤ F (trial n) := by
    rw [F_mid hy (h.x.2.trans h₂), F_low ht']
    have hx := pow_le_pow_left₀ h₁ h.x.1 2
    have hg := mul_le_mul_of_nonneg_left h.y.1 (by norm_num [c] : 0 ≤ c)
    linarith only [hx,hg,show -c * (Y n + c) = -c * trial n by rw [ht],h₃]
  apply hu
  rw [x_next, if_neg hf, clip_neg ht',ht]
  constructor <;> linarith only [h₄,h₅,h.y.1,h.y.2]

def Cell.Left (s : Cell) : Prop := s.x' ≤ -c ∧ s.y' + c ≤ s.x

lemma Holds.left (h : Holds n s) (hc : s.Left) :
    F (X n) ≤ F (trial n) ∧ Y n ≤ -c ∧ X (n+1) = X n + c := by
  have hc' : 0 ≤ c := by norm_num [c]
  have hx := h.x.2.trans hc.1
  have hy : Y n ≤ -c := by linarith only [h.y.2,hc.2,h.x.1,hx,hc']
  have ht : trial n = Y n + c := by rw [trial_eq,clip_neg hy,sub_neg_eq_add]
  have he : trial n ≤ X n := by linarith only [ht,h.y.2,hc.2,h.x.1]
  have hf : F (X n) ≤ F (trial n) := by
    rw [F_low hx, F_low (he.trans hx)]
    linarith only [mul_le_mul_of_nonneg_left he hc']
  exact ⟨hf,hy,by rw [x_next,if_pos hf,clip_neg hx,sub_neg_eq_add]⟩

def Cell.MoveLeft (s u : Cell) : Prop :=
  s.Negative u ∧ s.Left ∧ u.x ≤ s.x + c ∧ s.x' + c ≤ u.x'

lemma Holds.moveLeft (h : Holds n s) (hc : s.MoveLeft u) : Holds (n+1) u := by
  obtain ⟨hr,h₁,h₂,h₃⟩ := hc
  apply (h.negative hr).2.2.2
  rw [(h.left h₁).2.2]
  constructor <;> linarith only [h₂,h₃,h.x.1,h.x.2]

end TypeIResidual
