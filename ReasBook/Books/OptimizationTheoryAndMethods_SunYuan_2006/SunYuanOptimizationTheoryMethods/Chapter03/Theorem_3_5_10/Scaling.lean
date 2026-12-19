/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_10
import ReasLib.Analysis.Calculus.Gradient.Quadratic

/-!
# Scaling and direction conditions in Sun–Yuan 3.5.10 and 3.5.11

The two Wolfe tests are invariant under rescaling the step together with the
two directions. An explicit polynomial has compact sublevels and just three
critical points. Moving along one coordinate leaves the other gradient
component untouched, with negative curvature in the intermediate coordinate.
-/

open Filter Topology

noncomputable section

namespace SunYuan.WolfeExample

local notation "V" => EuclideanSpace ℝ (Fin 3)

def W (a b c : ℝ) : V := WithLp.toLp 2 ![a, b, c]
def f (x : V) : ℝ := ‖x‖^2 / 2 + (x 1 * x 1 / 2 - 1) ^ 2

private lemma wInner (a b c u v w : ℝ) :
    inner ℝ (W a b c) (W u v w) = a*u + b*v + c*w := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, W]
  ring

private lemma f_at (t : ℝ) : f (W t 0 1) = t^2 / 2 + 3 / 2 := by
  rw [f, ← real_inner_self_eq_norm_sq, wInner]
  simp [W]
  ring

theorem smooth : ContDiff ℝ 2 f := by
  have hp : ContDiff ℝ 2 (fun x : V => x 1) := (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff
  exact ((contDiff_norm_sq ℝ).div_const 2).add
    ((((hp.mul hp).div_const 2).sub contDiff_const).pow 2)

private lemma gradient_formula (x : V) :
    gradient f x = x + (x 1 ^ 3 - 2 * x 1) • W 0 1 0 := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp := p.hasFDerivAt (x := x)
  have h₁ := (hasGradientAt_half_squared_norm_div_two x).hasFDerivAt
  have h₂ := ((hp.mul hp).const_mul (1/2)).sub_const 1
  have hh := h₁.add (h₂.mul h₂)
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hh using 1
  · funext y
    simp [f, p, sq]
    ring
  · ext y
    simp [p, W, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_succ]
    ring

private lemma grad (t : ℝ) : gradient f (W t 0 1) = W t 0 1 := by
  simp [gradient_formula, W]

private lemma curve (t b : ℝ) : hessianQuadraticAt f (W t 0 1) (W 0 b 0) = -b^2 := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  let z := W t 0 1
  have hp := p.hasFDerivAt (x := z)
  have hg := (((hasDerivAt_id' (p z)).pow 3).sub
    ((hasDerivAt_id' (p z)).const_mul 2)).comp_hasFDerivAt z hp
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).add (hg.smul_const (W 0 1 0))
  change inner ℝ (W 0 b 0) (fderiv ℝ (gradient f) z (W 0 b 0)) = _
  rw [show gradient f = _ from funext gradient_formula]
  have hder := h.fderiv
  dsimp only [Function.comp_def, id] at hder
  erw [hder]
  simp [p, z, W, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem compact (w : V) : IsCompact (negativeCurvatureLevelSet Set.univ f w) := by
  have closed : IsClosed (negativeCurvatureLevelSet Set.univ f w) :=
    isClosed_univ.inter (isClosed_Iic.preimage smooth.continuous)
  apply (isCompact_closedBall (0 : V) (Real.sqrt (2*f w))).of_isClosed_subset closed
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : f x ≤ f w := hx.2
  exact Real.le_sqrt_of_sq_le (by unfold f at h ⊢; linarith [sq_nonneg (x 1 * x 1 / 2 - 1)])

private lemma grad_zero {x : V} (h : IsStationaryPoint f x) : gradient f x = 0 := by
  change HasFDerivAt f 0 x at h
  simp [gradient, h.fderiv]

theorem finite (w : V) :
    Set.Finite (negativeCurvatureStationaryPointsInLevelSet Set.univ f w) := by
  apply (Set.finite_singleton (W 0 0 0) |>.insert (W 0 1 0) |>.insert (W 0 (-1) 0)).subset
  intro x hx
  have hz := grad_zero hx.2
  rw [gradient_formula] at hz
  have h0 := congrArg (fun y : V => y 0) hz
  have h1 := congrArg (fun y : V => y 1) hz
  have h2 := congrArg (fun y : V => y 2) hz
  simp [W] at h0 h1 h2
  have he : (x 1 + 1) * (x 1 - 1) * x 1 = 0 := by linarith
  have he' : x = W 0 (x 1) 0 := by
    ext i
    fin_cases i <;> simp [W, h0, h2]
  rw [he']
  rcases mul_eq_zero.mp he with h | h
  · rcases mul_eq_zero.mp h with h | h
    · simp [show x 1 = -1 by linarith]
    · simp [show x 1 = 1 by linarith]
  · simp [h]

def t (k : ℕ) : ℝ := (1/2 : ℝ)^k
def x (k : ℕ) : V := W (t k) 0 1
def d (b : ℕ → ℝ) (k : ℕ) : V := W 0 (b k) 0
def s (b : ℕ → ℝ) (k : ℕ) : V :=
  W (-(b k ^ 2) / (2 * t k)) (-(b k ^ 2) / t k) 0
def α (b : ℕ → ℝ) (k : ℕ) : ℝ := t k / b k

private lemma tpos (k : ℕ) : 0 < t k := by unfold t; positivity

private lemma succ (k : ℕ) : t (k+1) = t k / 2 := by
  rw [t, pow_succ, t]
  ring

private lemma point (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (k : ℕ) :
    x (k+1) = negativeCurvatureSearchPath (x k) (s b k) (d b k) (α b k) := by
  have ht := tpos k
  have hp := hb k
  ext i
  fin_cases i <;> simp [x, succ, negativeCurvatureSearchPath, s, d, α, W] <;>
    field_simp <;> ring

private lemma pairing (b : ℕ → ℝ) (k : ℕ) :
    inner ℝ (s b k) (gradient f (x k)) = -(b k)^2 / 2 := by
  have ht := tpos k
  rw [x, grad, s, wInner]
  field_simp
  ring

private lemma orth (b : ℕ → ℝ) (k : ℕ) :
    inner ℝ (d b k) (gradient f (x k)) = 0 := by
  rw [x, grad, d, wInner]
  ring

private lemma initial (b : ℕ → ℝ) (k : ℕ) :
    negativeCurvatureInitialCurvature f (x k) (s b k) (d b k) = -2 * b k ^ 2 := by
  rw [negativeCurvatureInitialCurvature, pairing, x, d, curve]
  ring

private lemma finalSlope (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (k : ℕ) :
    negativeCurvaturePathSlope f (x k) (s b k) (d b k) (α b k) = -t k * b k / 2 := by
  have ht := tpos k
  have hp := hb k
  rw [negativeCurvaturePathSlope, ← point b hb, x, grad, inner_add_left,
    real_inner_smul_left, d, s, wInner, wInner, α, succ]
  field_simp
  ring

theorem run (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) :
    SecondOrderWolfeRun f Set.univ (x 0) x (s b) (d b) (α b) (1/4) (1/2) := by
  refine ⟨rfl, fun _ => Set.mem_univ _, by constructor <;> norm_num,
    by constructor <;> norm_num, fun k => div_pos (tpos k) (hb k),
    point b hb, ?_, ?_, ?_⟩
  · intro k
    have h := sq_pos_of_pos (hb k)
    refine Or.inl ⟨?_, by rw [pairing]; linarith, (orth b k).le⟩
    change hessianQuadraticAt f (x k) (d b k) < 0
    rw [x, d, curve]
    exact neg_neg_of_pos h
  · intro k
    have hp := hb k
    rw [initial, x, x, f_at, f_at, succ, α]
    field_simp
    nlinarith [sq_nonneg (t k)]
  · intro k
    have ht := tpos k
    have hp := hb k
    rw [orth, initial, finalSlope b hb, α]
    field_simp
    nlinarith

/-- Both limits (3.5.56) fail without quantitative control on the search pairs.
The curvature direction is a unit vector. -/
theorem unbounded_counterexample :
    ContDiff ℝ 2 f ∧ IsCompact (negativeCurvatureLevelSet Set.univ f (x 0)) ∧
    ∃ s d : ℕ → V, ∃ a : ℕ → ℝ,
      SecondOrderWolfeRun f Set.univ (x 0) x s d a (1/4) (1/2) ∧
      (∀ k, ‖d k‖ = 1) ∧
      ¬ Tendsto (fun k => inner ℝ (s k) (gradient f (x k))) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k => hessianQuadraticAt f (x k) (d k)) atTop (𝓝 0) := by
  refine ⟨smooth, compact _, _, _, _, run (fun _ => 1) (fun _ => zero_lt_one), ?_, ?_, ?_⟩
  · intro k
    apply le_antisymm
    · apply le_of_sq_le_sq _ zero_le_one
      rw [← real_inner_self_eq_norm_sq, d, wInner]
      norm_num
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [← real_inner_self_eq_norm_sq, d, wInner]
      norm_num
  · intro h
    simp only [pairing] at h
    have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this
  · intro h
    simp only [x, d, curve] at h
    have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this

/-- With the same points, a bounded pair and unit step now satisfy the tests.
Nonetheless the limit is nonstationary and has strictly negative curvature.
The level set has finitely many critical points. -/
theorem bounded_counterexample :
    ContDiff ℝ 2 f ∧ IsCompact (negativeCurvatureLevelSet Set.univ f (x 0)) ∧
    Set.Finite (negativeCurvatureStationaryPointsInLevelSet Set.univ f (x 0)) ∧
    BoundedWolfePairSequence f Set.univ (x 0) x (s t) (d t) (α t) (1/4) (1/2) ∧
    (∀ k, α t k = 1) ∧ Tendsto x atTop (𝓝 (W 0 0 1)) ∧
    ¬ IsStationaryPoint f (W 0 0 1) ∧ ¬ HasPositiveSemidefiniteHessianAt f (W 0 0 1) := by
  have hle (k : ℕ) : t k ≤ 1 :=
    pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  refine ⟨smooth, compact _, finite _, ⟨run t tpos, ⟨2, by norm_num, ?_⟩,
    ⟨1, le_rfl, ?_⟩⟩, fun k => div_self (tpos k).ne', ?_, ?_, ?_⟩
  · intro k
    have ht := tpos k
    have he : s t k = W (-t k / 2) (-t k) 0 := by
      unfold s
      congr 1 <;> field_simp
    apply le_of_sq_le_sq _ (by norm_num)
    rw [he, ← real_inner_self_eq_norm_sq, wInner]
    nlinarith [hle k]
  · intro k
    apply le_of_sq_le_sq _ zero_le_one
    rw [← real_inner_self_eq_norm_sq, d, wInner]
    nlinarith [hle k, tpos k]
  · have ht : Tendsto t atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have he : x = fun k => t k • W 1 0 0 + W 0 0 1 := by
      funext k
      ext i
      fin_cases i <;> simp [x, W]
    rw [he]
    simpa using! (ht.smul_const (W 1 0 0)).add_const (W 0 0 1)
  · intro h
    have he := grad_zero h
    rw [grad] at he
    have he' := congrArg (fun v : V => v 2) he
    simp [W] at he'
  · intro h
    have he := h.2 (W 0 1 0)
    rw [curve] at he
    norm_num at he

end SunYuan.WolfeExample
