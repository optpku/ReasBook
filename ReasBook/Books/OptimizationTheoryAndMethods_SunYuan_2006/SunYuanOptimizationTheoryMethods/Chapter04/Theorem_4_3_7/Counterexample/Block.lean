/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.State

/-! # The conjugate step and propagation of the invariant region -/

noncomputable section

namespace TwoStepRestart

namespace Middle

variable {A : State} (m : Middle A)

def k : ℝ := A.p*m.s*(1+m.s*A.t)

theorem kpos : 0 < m.k := by
  have hp := A.ok.pos
  have ht := A.ok.tpos
  have hs := m.info.spos
  unfold k
  positivity

def d : V := !₂[m.k*m.v,-m.k]

theorem d₀ : m.d 0 = m.k*m.v := rfl
theorem d₁ : m.d 1 = -m.k := rfl

/-- The old and new gradients are orthogonal. In particular both FR and
PRP give the same coefficient, regardless of their mixing weight. -/
theorem beta (w : ℝ) : NonlinearCG.coeff w (G A.x) (G m.y) = m.s^2 := by
  rw [NonlinearCG.coeff, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr A.nz)),
    inner_sub_right, real_inner_smul_right, dot, dot, norm_sq, m.gx, m.gy, A.gx, A.gy]
  ring

theorem direction (w : ℝ) :
    ConjugateGradientRun.weightedCandidate w (G A.x) (G m.y) (-G A.x) = m.d := by
  rw [ConjugateGradientRun.weightedCandidate, m.beta]
  ext i
  fin_cases i
  · change (-G m.y + m.s^2 • -G A.x) 0 = m.d 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.neg_apply,
      smul_eq_mul, m.gx, A.gx, d₀, k]
    linear_combination -A.p*m.s*m.info.ratio
  · change (-G m.y + m.s^2 • -G A.x) 1 = m.d 1
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.neg_apply,
      smul_eq_mul, m.gy, A.gy, d₁, k]
    ring

theorem descent : inner ℝ (G m.y) m.d < 0 := by
  have hp := A.ok.pos
  have ht := A.ok.tpos
  have hs := m.info.spos
  have hv := m.info.vpos
  have hk := m.kpos
  rw [dot, m.gx, m.gy, d₀, d₁]
  apply neg_pos.mp
  rw [show -(-A.t*A.p*m.s*(m.k*m.v)+A.p*m.s*(-m.k)) =
      A.p*m.s*m.k*(1+A.t*m.v) by ring]
  positivity

theorem nz : G m.y ≠ 0 := by
  intro h
  have hd := m.descent
  rw [h, inner_zero_left] at hd
  exact lt_irrefl _ hd

end Middle

structure Block (A : State) where
  mid : Middle A
  b : ℝ
  next : State
  update : next.x = mid.y + b • mid.d
  exact_b : IsExactLineSearchStepOnNonnegativeRay f mid.y mid.d b
  lo : A.p^2*A.t/100000 ≤ next.p
  hi : next.p ≤ A.p^2*A.t
  rat : next.t = mid.v

theorem exists_block (A : State) : Nonempty (Block A) := by
  obtain ⟨m⟩ := exists_middle A
  obtain ⟨b, _, he, hd, _⟩ := search m.descent
  let x := m.y + b • m.d
  let w := sumCoord x
  let q := G x 0
  let a := b*m.k
  change inner ℝ (G x) m.d = 0 at hd
  rw [dot, m.d₀, m.d₁] at hd
  have hg : G x 1 = q*m.v := by
    apply mul_left_cancel₀ m.kpos.ne'
    unfold q
    linarith only [hd]
  obtain ⟨hu, h₀, h₁⟩ := move (x := m.y) (d := m.d) (y := x) b rfl
  rw [m.d₀,m.d₁] at hu
  rw [m.gx,m.d₀] at h₀
  rw [m.gy,m.d₁] at h₁
  have hw : w = sumCoord m.y + a*(m.v-1) := by unfold w a; linarith only [hu]
  have hi := congrArg (slope (sumCoord m.y) w * ·) hw
  have hx : q = -A.t*A.p*m.s+a*(2*m.v+slope (sumCoord m.y) w*(m.v-1)) := by
    unfold w a at hi ⊢
    unfold q
    linarith only [h₀, hi]
  have hy : q*m.v = A.p*m.s+a*(-1+slope (sumCoord m.y) w*(m.v-1)) := by
    rw [← hg]
    unfold w a at hi ⊢
    linarith only [h₁, hi]
  obtain ⟨ok, hlo, hhi⟩ := second m.info hw hx hy
  exact ⟨⟨m,b,⟨x,q,m.v,ok,rfl,hg⟩,rfl,he,hlo,hhi,rfl⟩⟩

def block (A : State) : Block A := Classical.choice (exists_block A)

end TwoStepRestart
