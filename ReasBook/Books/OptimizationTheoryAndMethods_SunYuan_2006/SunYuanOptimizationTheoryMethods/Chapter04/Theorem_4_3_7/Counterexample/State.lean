/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.Objective
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.Second

/-! # A nonempty invariant region and the first step of a restart block -/

noncomputable section

namespace TwoStepRestart

structure State where
  x : V
  p : ℝ
  t : ℝ
  ok : Range p t
  gx : G x 0 = p
  gy : G x 1 = p*t

def initial : State where
  x := !₂[1/1000,1/8000]
  p := G !₂[1/1000,1/8000] 0
  t := G !₂[1/1000,1/8000] 1 / G !₂[1/1000,1/8000] 0
  ok := by constructor <;> norm_num [G, bump, sumCoord]
  gx := rfl
  gy := by norm_num [G, bump, sumCoord]

theorem State.nz (A : State) : G A.x ≠ 0 := by
  intro h
  apply A.ok.pos.ne'
  rw [← A.gx, h]
  rfl

theorem State.descent (A : State) : inner ℝ (G A.x) (-G A.x) < 0 := by
  rw [inner_neg_right, real_inner_self_eq_norm_sq]
  exact neg_neg_of_pos (pow_pos (norm_pos_iff.mpr A.nz) 2)

theorem move {x d y : V} (a : ℝ) (he : y = x + a • d) :
    sumCoord y = sumCoord x + a*(d 0 + d 1) ∧
    G y 0 = G x 0 + 2*a*d 0 + slope (sumCoord x) (sumCoord y)*(sumCoord y-sumCoord x) ∧
    G y 1 = G x 1 + a*d 1 + slope (sumCoord x) (sumCoord y)*(sumCoord y-sumCoord x) := by
  have hc (i : Fin 2) : y i = x i + a*d i := by
    rw [he, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · unfold sumCoord
    rw [hc, hc]
    ring
  · rw [G₀, G₀]
    linarith only [hc 0, secant (sumCoord x) (sumCoord y)]
  · rw [G₁, G₁]
    linarith only [hc 1, secant (sumCoord x) (sumCoord y)]

structure Middle (A : State) where
  y : V
  a : ℝ
  s : ℝ
  v : ℝ
  update : y = A.x + a • (-G A.x)
  exact_a : IsExactLineSearchStepOnNonnegativeRay f A.x (-G A.x) a
  gx : G y 0 = -A.t*A.p*s
  gy : G y 1 = A.p*s
  info : First A.p A.t (sumCoord A.x) (sumCoord y) s v

theorem exists_middle (A : State) : Nonempty (Middle A) := by
  obtain ⟨a, _, he, hd, _⟩ := search A.descent
  let y := A.x + a • (-G A.x)
  let z := sumCoord A.x
  let m := sumCoord y
  let s := A.t-a*(A.t+slope z m*(1+A.t))
  have hstart : 2*z+3*bump z = A.p+2*A.p*A.t := by
    have hx := A.gx
    have hy := A.gy
    rw [G₀] at hx
    rw [G₁] at hy
    unfold z sumCoord at *
    linarith only [hx, hy]
  obtain ⟨hu, h₀, h₁⟩ := move (x := A.x) (d := -G A.x) (y := y) a rfl
  simp only [PiLp.neg_apply, A.gx, A.gy] at hu h₀ h₁
  have hm : m = z-a*A.p*(1+A.t) := by unfold m z; linarith only [hu]
  have hi := congrArg (slope z m * ·) hm
  have hx : G y 0 = A.p*(1-a*(2+slope z m*(1+A.t))) := by
    unfold m z at hi ⊢
    linarith only [h₀, hi]
  have hy : G y 1 = A.p*s := by
    unfold s
    unfold m z at hi ⊢
    linarith only [h₁, hi]
  change inner ℝ (G y) (-G A.x) = 0 at hd
  rw [inner_neg_right, neg_eq_zero, dot, A.gx, A.gy] at hd
  have ho : G y 0+A.t*G y 1 = 0 :=
    (mul_eq_zero.mp (show A.p*(G y 0+A.t*G y 1) = 0 by
      linarith only [hd])).resolve_left A.ok.pos.ne'
  have hg : G y 0 = -A.t*A.p*s := by rw [hy] at ho; linarith only [ho]
  have ha : a*(2+A.t^2+slope z m*(1+A.t)^2) = 1+A.t^2 := by
    apply mul_left_cancel₀ A.ok.pos.ne'
    unfold s at hg
    linarith only [hx, hg]
  exact ⟨⟨y, a, s, _, rfl, he, hg, hy, first A.ok hstart hm ha rfl⟩⟩

end TwoStepRestart
