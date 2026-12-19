/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_9
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Common
import ReasLib.Analysis.InnerProductSpace.PositiveLimit
import ReasLib.Optimization.LineSearch.Goldfarb

/-!
# Goldfarb arcs, Sun–Yuan 3.5.8–9, pp. 159–160

We use the arc with first-order coefficient `s` and second-order coefficient `d`.
For the on-going case a cluster argument with a fixed geometric trial avoids
assuming a unit direction with curvature bounded strictly away from zero.
-/

open Filter Topology

noncomputable section

namespace Goldfarb

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

def Active (f : V → ℝ) (y : V) : Prop := ∃ u v, IsDescentPairAt f y u v

/-- A quantitative choice of descent pairs. For example one may use the
negative gradient and, in negative curvature, a least eigenvector scaled
by the square root of the magnitude of its eigenvalue. -/
structure Run (D : Set V) (f : V → ℝ) (γ ρ : ℝ) (x₀ : V) (x s d : ℕ → V) (i : ℕ → ℕ)
    (c : ℝ) : Prop where
  dom : IsOpen D
  smooth : ContDiffOn ℝ 2 f D
  compact : IsCompact (negativeCurvatureLevelSet D f x₀)
  algorithm : IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d i
  tail : ∀ k, negativeCurvatureDirectionMethodExtraStopsAt f x k → ∀ j, k ≤ j → x j = x k
  s_bounded : Bornology.IsBounded (Set.range s)
  d_bounded : Bornology.IsBounded (Set.range d)
  pos : 0 < c
  descent : ∀ k, Active f (x k) → c * ‖s k‖^2 ≤ -inner ℝ (s k) (gradient f (x k))
  grad : ∀ k, Active f (x k) → c * ‖gradient f (x k)‖ ≤ ‖s k‖
  curvature : ∀ k, Active f (x k) → c * ‖d k‖^4 ≤ -hessianQuadraticAt f (x k) (d k)
  detect : ∀ k, Active f (x k) → ∀ v, -c * hessianQuadraticAt f (x k) v ≤ ‖d k‖^2 * ‖v‖^2

namespace Run

variable {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {x s d : ℕ → EuclideanSpace ℝ (Fin n)}
  {γ ρ c : ℝ} {i : ℕ → ℕ}
  (R : Run D f γ ρ x₀ x s d i c)

include R

lemma level (k : ℕ) : x k ∈ negativeCurvatureLevelSet D f x₀ :=
  extraIterates_memLevelSet R.algorithm R.tail k

lemma gap : Tendsto (fun k => f (x k) - f (x (k+1))) atTop (𝓝 0) :=
  objectiveGap_tendsto_zero R.smooth R.compact R.algorithm R.tail

private lemma comparison {k j : ℕ} (ha : Active f (x k))
    (hj : negativeCurvatureArcAccepts f (x k) (s k) (d k) γ ρ j) :
    ρ * (γ^j * (-inner ℝ (s k) (gradient f (x k))) +
      1/2 * γ^(4*j) * (-hessianQuadraticAt f (x k) (d k))) ≤ f (x k) - f (x (k+1)) := by
  have hi := R.algorithm.acceptedIndex_isSmallest k ha
  have hij : i k ≤ j := le_of_not_gt fun h => hi.2 j h hj
  have hg := R.algorithm.gamma_mem
  have hρ := R.algorithm.rho_mem
  have hd := (R.algorithm.continuesAt k ha).1
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hg.1.le hg.2.le hij) (neg_nonneg.mpr hd.inner_left_nonpos)
  have h2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hg.1.le hg.2.le (Nat.mul_le_mul_left 4 hij))
    (neg_nonneg.mpr hd.hessianQuadratic_nonpos)
  have hacc := hi.1
  unfold negativeCurvatureArcAccepts at hacc
  rw [R.algorithm.next_eq k ha]
  linarith only [hacc, mul_le_mul_of_nonneg_left h1 hρ.1.le, mul_le_mul_of_nonneg_left h2 hρ.1.le]

private lemma hess_limit {y v : V} {φ : ℕ → ℕ} {u : ℕ → V}
    (hy : y ∈ D) (hx : Tendsto (x ∘ φ) atTop (𝓝 y)) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun k => hessianQuadraticAt f (x (φ k)) (u k)) atTop
      (𝓝 (hessianQuadraticAt f y v)) := by
  have hH : Tendsto (hessianAt f ∘ (x ∘ φ)) atTop (𝓝 (hessianAt f y)) :=
    (continuousAt_gradientFDeriv_of_contDiffOn f R.dom R.smooth hy).tendsto.comp hx
  exact hu.inner ((Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
    (hH.prodMk_nhds hu))

/-- At any joint cluster point, the first-order and curvature components vanish.
We use minimum accepted index only to compare with one fixed strict trial. -/
lemma cluster {y u v : V} {φ : ℕ → ℕ}
    (ha : ∀ k, Active f (x k)) (hφ : StrictMono φ)
    (hx : Tendsto (x ∘ φ) atTop (𝓝 y)) (hs : Tendsto (s ∘ φ) atTop (𝓝 u))
    (hd : Tendsto (d ∘ φ) atTop (𝓝 v)) :
    u = 0 ∧ v = 0 ∧ gradient f y = 0 ∧ HasPositiveSemidefiniteHessianAt f y := by
  have hyL : y ∈ negativeCurvatureLevelSet D f x₀ :=
    R.compact.isClosed.mem_of_tendsto hx (Eventually.of_forall fun k => R.level (φ k))
  have hf : ContDiffAt ℝ 2 f y := R.smooth.contDiffAt (R.dom.mem_nhds hyL.1)
  have hg : ContDiffAt ℝ 1 (gradient f) y := hf.gradient_succ (n := 1)
  have hγ := R.algorithm.gamma_mem
  have hρ := R.algorithm.rho_mem
  have ht := hg.continuousAt.tendsto.comp hx
  have h1 := hs.inner (𝕜 := ℝ) ht
  have h2 := R.hess_limit hyL.1 hx hd
  have hs0 : c * ‖u‖^2 ≤ -inner ℝ u (gradient f y) :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hs.norm.pow 2)) h1.neg
      (Eventually.of_forall fun k => R.descent (φ k) (ha _))
  have hd0 : c * ‖v‖^4 ≤ -hessianQuadraticAt f y v :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hd.norm.pow 4)) h2.neg
      (Eventually.of_forall fun k => R.curvature (φ k) (ha _))
  have hG : c * ‖gradient f y‖ ≤ ‖u‖ :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul ht.norm) hs.norm
      (Eventually.of_forall fun k => R.grad (φ k) (ha _))
  have hc := R.pos
  have hg0 (hu : u = 0) : gradient f y = 0 := by
    rw [hu, norm_zero] at hG
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hG hc)
  have huv : u = 0 ∧ v = 0 := by
    by_contra hne
    have htr : inner ℝ u (gradient f y) < 0 ∨
        u = 0 ∧ gradient f y = 0 ∧ hessianQuadraticAt f y v < 0 := by
      by_cases hu : u = 0
      · have hv : v ≠ 0 := fun he => hne ⟨hu, he⟩
        exact Or.inr ⟨hu, hg0 hu, by linarith [mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 4)]⟩
      · exact Or.inl (by linarith [mul_pos hc (pow_pos (norm_pos_iff.mpr hu) 2)])
    obtain ⟨j, htrial, hlt⟩ := exists_strict_trial hγ hρ.2 hf htr
    have hval := htrial.continuousAt.tendsto.comp
      ((hx.add (hs.const_smul (γ^j))).add (hd.const_smul ((γ^j)^2)))
    have hcost := ((h1.const_mul (γ^j)).add (h2.const_mul (1/2*γ^(4*j)))).const_mul ρ
    have htest := (hval.sub (hf.continuousAt.tendsto.comp hx)).eventually_lt hcost hlt
    have hnonneg : 0 ≤ ρ * (γ^j * inner ℝ u (gradient f y) +
        (1/2 * γ^(4*j)) * hessianQuadraticAt f y v) := by
      have hneg : -(ρ * (γ^j * inner ℝ u (gradient f y) +
          (1/2 * γ^(4*j)) * hessianQuadraticAt f y v)) ≤ 0 := by
        apply le_of_tendsto_of_tendsto hcost.neg (R.gap.comp hφ.tendsto_atTop)
        filter_upwards [htest] with k hk
        have hcomp := R.comparison (j := j) (k := φ k) (ha _) hk.le
        simp only [Function.comp_apply]
        linarith only [hcomp]
      exact neg_nonpos.mp hneg
    have hj := hγ.1
    have hp := hρ.1
    have hm : inner ℝ u (gradient f y) ≤ 0 := by linarith [mul_nonneg hc.le (sq_nonneg ‖u‖)]
    have hq : hessianQuadraticAt f y v ≤ 0 := by
      linarith [mul_nonneg hc.le (show 0 ≤ ‖v‖^4 by positivity)]
    rcases htr with ht' | ⟨_, _, ht'⟩
    · exact hnonneg.not_gt (mul_neg_of_pos_of_neg hp (add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (pow_pos hj _) ht') (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq)))
    · exact hnonneg.not_gt (mul_neg_of_pos_of_neg hp (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hm) (mul_neg_of_pos_of_neg (by positivity) ht')))
  refine ⟨huv.1, huv.2, hg0 huv.1, hg.differentiableAt_one, fun w => ?_⟩
  have hbound : -c * hessianQuadraticAt f y w ≤ ‖v‖^2 * ‖w‖^2 :=
    le_of_tendsto_of_tendsto
      ((R.hess_limit hyL.1 hx (tendsto_const_nhds (x := w))).const_mul (-c))
      ((hd.norm.pow 2).mul_const _) (Eventually.of_forall fun k => R.detect (φ k) (ha _) w)
  rw [huv.2, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hbound
  nlinarith

/-- Theorem 3.5.8 on the actual Goldfarb arc. This is the active case.
On a stopped run the directions after the stop are unspecified. -/
theorem directions_tendsto_zero (ha : ∀ k, Active f (x k)) :
    Tendsto s atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) := by
  let P := fun k => (s k, d k)
  have hP : Tendsto P atTop (𝓝 (0, 0)) := by
    by_contra hn
    rw [Metric.tendsto_nhds] at hn
    push Not at hn
    obtain ⟨ε, he, hfreq⟩ := hn
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨y, _, ψ, hψ, ht⟩ :=
      R.compact.tendsto_subseq (x := x ∘ φ) (fun j => R.level (φ j))
    have hcp := R.s_bounded.isCompact_closure.prod R.d_bounded.isCompact_closure
    obtain ⟨⟨u,v⟩, _, θ, hθ, hlim⟩ :=
      hcp.tendsto_subseq (x := P ∘ φ ∘ ψ) (fun j =>
        ⟨subset_closure (Set.mem_range_self _), subset_closure (Set.mem_range_self _)⟩)
    obtain ⟨hu, hv, _⟩ := R.cluster ha (hφ.comp (hψ.comp hθ))
      (ht.comp hθ.tendsto_atTop) hlim.fst_nhds hlim.snd_nhds
    change u = 0 at hu
    change v = 0 at hv
    subst u v
    have hlt := Metric.tendsto_nhds.mp hlim ε he
    obtain ⟨j, hj⟩ := hlt.exists
    exact (hbad (ψ (θ j))).not_gt hj
  exact ⟨hP.fst_nhds, hP.snd_nhds⟩

private lemma step_tendsto_zero (ha : ∀ k, Active f (x k)) :
    Tendsto (fun k => x (k+1) - x k) atTop (𝓝 0) := by
  obtain ⟨hs, hd⟩ := R.directions_tendsto_zero ha
  have hγ := R.algorithm.gamma_mem
  have hb (a : ℕ → ℕ) : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ (fun k => γ ^ (a k))) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards with k
    rw [Function.comp_apply, Real.norm_of_nonneg (pow_nonneg hγ.1.le _)]
    exact pow_le_one₀ hγ.1.le hγ.2.le
  have ht := ((hb i).smul_tendsto_zero hs).add
    ((hb (fun k => i k * 2)).smul_tendsto_zero hd)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with k
  rw [R.algorithm.next_eq k (ha k), negativeCurvatureArcTrialPoint, pow_mul]
  abel

private lemma solution_of_tendsto {y : V} (ht : Tendsto x atTop (𝓝 y)) :
    y ∈ negativeCurvatureLevelSet D f x₀ ∧ gradient f y = 0 ∧
      HasPositiveSemidefiniteHessianAt f y := by
  have hy := R.compact.isClosed.mem_of_tendsto ht (Eventually.of_forall R.level)
  refine ⟨hy, ?_⟩
  by_cases hstop : ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k
  · obtain ⟨k, hk⟩ := hstop
    have ht' : Tendsto x atTop (𝓝 (x k)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono (fun j hj => (R.tail k hk j hj).symm))
    rw [tendsto_nhds_unique ht ht']
    have hf := R.smooth.contDiffAt (R.dom.mem_nhds (R.algorithm.iterates_mem k))
    exact (negativeCurvatureDirectionMethodExtraStopsAt_iff f x k
      (hf.gradient_succ (n := 1)).differentiableAt_one).mp hk
  · have ha : ∀ k, Active f (x k) := fun k => not_not.mp fun hk => hstop ⟨k,hk⟩
    obtain ⟨hs, hd⟩ := R.directions_tendsto_zero ha
    exact (R.cluster ha strictMono_id ht hs hd).2.2

omit R in
private lemma stationary {y : V} (hf : ContDiffAt ℝ 2 f y) (hg : gradient f y = 0) :
    IsStationaryPoint f y := by
  have h := (hf.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt
  rw [hg, map_zero] at h
  exact h

/-- Convergence under the finite critical set hypothesis of Theorem 3.5.9. -/
theorem tendsto_of_finite (hfin :
    Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀)) :
    ∃ y ∈ negativeCurvatureLevelSet D f x₀, Tendsto x atTop (𝓝 y) := by
  by_cases hstop : ∃ k, negativeCurvatureDirectionMethodExtraStopsAt f x k
  · obtain ⟨k, hk⟩ := hstop
    exact ⟨_, R.level k,
      tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono (fun j hj => (R.tail k hk j hj).symm))⟩
  have ha : ∀ k, Active f (x k) := fun k => not_not.mp fun hk => hstop ⟨k,hk⟩
  obtain ⟨hs, hd⟩ := R.directions_tendsto_zero ha
  have hc : ∀ {y : V} {φ : ℕ → ℕ}, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 y) →
      y ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ := by
    intro y φ hφ h
    have hy := R.compact.isClosed.mem_of_tendsto h (Eventually.of_forall fun k => R.level (φ k))
    have hg := (R.cluster ha hφ h (hs.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop)).2.2.1
    exact ⟨hy, stationary (R.smooth.contDiffAt (R.dom.mem_nhds hy.1)) hg⟩
  obtain ⟨z, hz, hzt⟩ := finiteCluster_tendsto_of_steps_tendsto_zero R.compact R.level
    hfin hc (R.step_tendsto_zero ha)
  exact ⟨z, hz.1, hzt⟩

theorem stationary_of_limit {y : V} (ht : Tendsto x atTop (𝓝 y)) : IsStationaryPoint f y :=
  stationary (R.smooth.contDiffAt (R.dom.mem_nhds (R.solution_of_tendsto ht).1.1))
    (R.solution_of_tendsto ht).2.1

theorem semidefinite_of_limit {y : V} (ht : Tendsto x atTop (𝓝 y)) :
    HasPositiveSemidefiniteHessianAt f y :=
  (R.solution_of_tendsto ht).2.2

theorem singular_of_limit {y : V} (ht : Tendsto x atTop (𝓝 y))
    (hinf : Set.Infinite {k : ℕ | ¬ HasPositiveSemidefiniteHessianAt f (x k)}) :
    Module.End.HasEigenvalue (hessianAt f y).toLinearMap 0 := by
  have hy := (R.solution_of_tendsto ht).1.1
  have hh : Tendsto (hessianAt f ∘ x) atTop (𝓝 (hessianAt f y)) :=
    (continuousAt_gradientFDeriv_of_contDiffOn f R.dom R.smooth hy).tendsto.comp ht
  apply Module.End.HasEigenvalue.zero_of_frequently_negative hh
    (NegativeCurvature.hessianAt_toLinearMap_isSymmetric_of_contDiffAt f
      (R.smooth.contDiffAt (R.dom.mem_nhds hy))) (R.semidefinite_of_limit ht).2
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨k, hk, hN⟩ := hinf.exists_gt N
  refine ⟨k, hN.le, ?_⟩
  by_contra! he
  have hf := R.smooth.contDiffAt (R.dom.mem_nhds (R.algorithm.iterates_mem k))
  exact hk ⟨(hf.gradient_succ (n := 1)).differentiableAt_one, he⟩

omit R in
/-- The choice `s = -∇f` and `‖d‖² = max(-λmin,0)` satisfies the assumptions
with unit comparison constants. Compactness supplies both uniform bounds. -/
theorem of_scaled {μ : ℕ → ℝ}
    (ho : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (ha : IsNegativeCurvatureDirectionMethodExtraSequenceOn D f γ ρ x₀ x s d i)
    (ht : ∀ k, negativeCurvatureDirectionMethodExtraStopsAt f x k → ∀ j, k ≤ j → x j = x k)
    (hs : ∀ k, s k = -gradient f (x k))
    (hmin : ∀ k, Active f (x k) → IsLeast
      {v : ℝ | Module.End.HasEigenvalue (hessianAt f (x k)).toLinearMap v} (μ k))
    (he : ∀ k, hessianAt f (x k) (d k) = μ k • d k)
    (hd : ∀ k, ‖d k‖^2 = max (-μ k) 0) :
    Run D f γ ρ x₀ x s d i 1 := by
  have hlevel := extraIterates_memLevelSet ha ht
  have eq (k : ℕ) : -hessianQuadraticAt f (x k) (d k) = ‖d k‖^4 := by
    rw [hessianQuadraticAt_eq_mul_normSq_of_eigenvector (he k),
      show ‖d k‖^4 = (‖d k‖^2)^2 by ring, hd]
    rcases le_total 0 (-μ k) with h | h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  refine ⟨ho, hf, hK, ha, ht, ?_, ?_, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · have hcont : ContinuousOn (fun y => -gradient f y) (negativeCurvatureLevelSet D f x₀) :=
      fun y hy => (continuousAt_gradient_of_contDiffOn f ho (hf.of_le (by norm_num))
        hy.1).neg.continuousWithinAt
    apply (hK.image_of_continuousOn hcont).isBounded.subset
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, hlevel k, (hs k).symm⟩
  · have hcont : ContinuousOn (hessianAt f) (negativeCurvatureLevelSet D f x₀) :=
      fun y hy => (continuousAt_gradientFDeriv_of_contDiffOn f ho hf hy.1).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    refine (Metric.isBounded_iff_subset_closedBall (0 : V)).mpr ⟨Real.sqrt C, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : d k = 0
    · simp [hz]
    apply Real.le_sqrt_of_sq_le
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
    calc
      _ = -hessianQuadraticAt f (x k) (d k) := by rw [eq]; ring
      _ ≤ ‖d k‖ * ‖hessianAt f (x k) (d k)‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖d k‖ * (C * ‖d k‖) := mul_le_mul_of_nonneg_left
        (((hessianAt f (x k)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hC _ (hlevel k)) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  · intro k _
    rw [hs, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq, neg_neg, one_mul]
  · intro k _
    rw [hs, norm_neg, one_mul]
  · intro k _
    rw [eq, one_mul]
  · intro k hk v
    by_cases hv : v = 0
    · simp [hv, hessianQuadraticAt]
    have hl := leastEigenvalue_le_hessianQuadraticFixedDirection f hv
      (hf.contDiffAt (ho.mem_nhds (ha.iterates_mem k))) (hmin k hk)
    rw [hd]
    exact le_trans (by linarith : -1 * hessianQuadraticAt f (x k) v ≤ -μ k * ‖v‖^2)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end Run
end Goldfarb
