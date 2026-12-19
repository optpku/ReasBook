/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionPulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From an incoming axial state to a finite violation in scaled coordinates
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

/-- On the incoming axis only the small longitudinal correction is active. -/
structure Approach (f : ℝ → ℝ → Jet) (D h : ℝ) : Prop where
  tiny : h ≤ 1e-2000
  axis : ∀ x, D+0.5 ≤ x → 0 ≤ (f x 0).xx ∧ 0 ≤ (f x 0).yy ∧
    (f x 0).xy = 0 ∧ (f x 0).gy = 0 ∧ -1e27*h^3 ≤ (f x 0).gx ∧ (f x 0).gx ≤ 0

def launch (D : ℝ) (n : ℕ) : State := ⟨D+n+1,0,0,0⟩

structure Inbound (D h : ℝ) (n i : ℕ) (p : State) : Prop where
  left : D+n+1-i ≤ p.X
  right : p.X ≤ D+n+1-i+i*(2e-500*h)
  axis : p.Y = 0
  zero : p.V = 0
  pos : 0 ≤ p.U
  bound : p.U ≤ 1e28*h^3*i

variable {f : ℝ → ℝ → Jet} {p q : State} {D h : ℝ} {n i : ℕ} {u : Displacement}

theorem Inbound.start (D h : ℝ) (n : ℕ) :
    Inbound D h n 0 (launch D n) := by
  constructor <;> simp [launch]

theorem small_square (hh : h ≤ 1e-2000) (hp : 0 < h) :
    1e479*h^3 ≤ (1e-500*h)^2 := by
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg h),sq_pos_of_pos hp]

theorem Inbound.place (b : Inbound D h n i p) (a : Approach f D h)
    (s : Size D h) (hi : (i:ℝ) ≤ 1e451) :
    D+n-i ≤ p.bx ∧ p.bx ≤ D+n-i+(2*i+1)*(1e-500*h) := by
  have he := (p.axis b.zero b.pos).2.1
  have hg : Real.sqrt p.U ≤ 1e-500*h := by
    apply le_of_sq_le_sq _ (by have := s.pos; positivity)
    rw [Real.sq_sqrt b.pos]
    linarith only [small_square a.tiny s.pos,b.bound,
      mul_le_mul_of_nonneg_left hi (pow_nonneg s.pos.le 3)]
  rw [State.bx,he]
  exact ⟨by linarith only [b.left,Real.sqrt_nonneg p.U],by linarith only [b.right,hg]⟩

theorem Inbound.advance (b : Inbound D h n i p) (a : Approach f D h)
    (s : Size D h) (hn : (n:ℝ) ≤ 1e451) (hi : i < n)
    (m : Move f p q u) : Inbound D h n (i+1) q := by
  have ht : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have hplace := b.place a s (by linarith)
  have he : D+0.5 ≤ p.bx := by linarith only [ht,hplace.1]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := a.axis _ he
  have hy : p.byCoord = 0 := by rw [State.byCoord,b.axis,(p.axis b.zero b.pos).2.2,add_zero]
  have hs := m.solve
  rw [hy] at hs
  have hv : u.dy = 0 := by
    by_contra! hv
    have hp : 0 < u.d := lt_of_lt_of_le (abs_pos.mpr hv) hs.second_le
    have hj := hs.row₂
    rw [h₃,h₄,zero_mul,zero_add] at hj
    exact (mul_ne_zero (by positivity) hv) hj
  have hx : u.dx ≤ 0 := by
    by_contra! hx
    have hp : 0 < u.d := lt_of_lt_of_le hx ((le_abs_self _).trans hs.first_le)
    have hj := hs.row₁
    rw [hv,mul_zero,add_zero] at hj
    exact (mul_pos (by positivity) hx).not_ge (hj.trans_le h₆)
  have hw : -u.dx ≤ 1e-500*h := by
    apply le_of_sq_le_sq _ (by have := s.pos; positivity)
    have hu := hs.horizontal h₁
    rw [abs_of_nonpos hx,abs_of_nonpos h₆,hv,abs_zero,mul_zero,add_zero] at hu
    linarith only [small_square a.tiny s.pos,h₅,hu,
      mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hs.first_le) (neg_nonneg.mpr hx),
      pow_pos s.pos 3]
  have hq : D+0.5 ≤ q.X := by linarith only [he,hx,m.x]
  have hy' : q.Y = 0 := by rw [m.y,hy,hv,sub_zero]
  obtain ⟨_,_,_,h₇,h₈,h₉⟩ := a.axis _ hq
  have hu := m.u
  rw [hy'] at hu
  refine ⟨?_,?_,hy',?_,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [m.x,hplace.1,hx]
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [m.x,hplace.2,hw]
  · rw [m.v,b.zero,hy',h₇,mul_zero,sub_zero]
  · linarith only [hu,h₉,b.pos]
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hu,h₈,b.bound,pow_pos s.pos 3]

theorem Approach.hit (a : Approach f D h) (s : Size D h) (b : Pulse f D h)
    (hn : (n:ℝ) ≤ 1e451) {x : ℕ → State} (hx : x 0 = launch D n)
    (j : ∀ i, ∃ u, Move f (x i) (x (i+1)) u) :
    Fired D h (x (n+1)) := by
  have hi : ∀ i, i ≤ n → Inbound D h n i (x i) := by
    intro i
    induction i with
    | zero => intro _; rw [hx]; exact Inbound.start _ _ _
    | succ i ih =>
      intro hh
      obtain ⟨u,hu⟩ := j i
      exact (ih (by omega)).advance a s hn hh hu
  have hp := hi n le_rfl
  obtain ⟨u,hu⟩ := j n
  refine b.fire s hu ?_ ?_ hp.zero ?_
  · obtain ⟨hl,hr⟩ := hp.place a s hn
    rw [abs_le]
    constructor <;> linarith only [hl,hr,s.pos,mul_le_mul_of_nonneg_right hn s.pos.le]
  · rw [State.byCoord,hp.axis,((x n).axis hp.zero hp.pos).2.2,add_zero]
  have hd : (n:ℝ) ≤ D := by
    apply (mul_le_mul_iff_left₀ s.pos).mp
    linarith only [mul_le_mul_of_nonneg_right hn s.pos.le,a.tiny,s.relation]
  rw [abs_of_nonneg hp.pos]
  exact hp.bound.trans (mul_le_mul_of_nonneg_left hd (by have := s.pos; positivity))

/-- All the hypotheses other than the update are pointwise properties
of the derivative field or of the objective. -/
theorem scaled_excursion {c : ℝ → ℝ} (a : Approach f D h) (r : Strip f c D h) (b : Pulse f D h)
    (hn : (n:ℝ) ≤ 1e451) {x : ℕ → State} (hx : x 0 = launch D n)
    (j : ∀ i, ∃ u, Move f (x i) (x (i+1)) u)
    {F : ℝ → ℝ → ℝ}
    (hf : ∀ x y, edge-2 ≤ x → x ≤ edge → |y| ≤ 0.000572*base x →
      0.499*base x*y^2 ≤ F x y) :
    ∃ i, 0.56 < F (x i).X (x i).Y :=
  Fired.violation r j (a.hit r.size b hn hx j) hf

end AcceleratedCubic.Excursion
