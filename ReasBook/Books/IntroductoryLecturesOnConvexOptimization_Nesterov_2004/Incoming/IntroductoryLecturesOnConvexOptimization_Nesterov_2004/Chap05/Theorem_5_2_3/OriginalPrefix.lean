/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_3.LogPath

/-! # The original aggregate lower bound fails with a centered infinite trajectory -/

noncomputable section
open Set InnerProductSpace
open scoped Gradient NewtonDecrement
namespace PathTail.LogPath
attribute [local instance] sc scUnit PathTail.pos reg

private def item (j : ℕ) :=
  let q := (state j).q
  q^2 / (2 * (1 + q + q^2)) + q^3 / (2 * (1+q) * (3+2*q)) +
    (path.t (j+1) : ℝ) * inner ℝ (∇ F (start : ℝ)) (path.y j - path.y (j+1))

private theorem item_bound (j : ℕ) : item j ≤ 12/100 := by
  let q := (state j).q
  have h₀ : 8/100 ≤ q := (state j).bounds.1
  have h₁ : q ≤ 1/10 := (state j).bounds.2
  have hp : 0 < q := by linarith
  have h₂ : q^2 ≤ 1/100 := by nlinarith
  have h₃ : q^3 ≤ 1/100 := by nlinarith [mul_le_mul_of_nonneg_right h₂ hp.le]
  have ha : q^2 / (2 * (1+q+q^2)) ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb : q^3 / (2 * (1+q) * (3+2*q)) ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold item
  exact (add_le_add (add_le_add ha hb) (prefix_pair j)).trans (by norm_num)

private theorem sum_bound : ∑ j ∈ Finset.range 20, item j ≤ 12/5 := by
  refine le_trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.range 20) => item_bound i) ?_
  norm_num

private theorem last_bound (k : ℕ) :
    let t : ℝ := path.t k
    let ψ := auxiliaryCentralPathObjective F start t
    (ψ (path.y k) - ψ (path.y (k+1))) +
      t * inner ℝ (∇ F (start : ℝ)) (path.y k - path.y (k+1)) ≤ 1/10 := by
  dsimp only
  rw [auxiliaryCentralPathObjective_apply, auxiliaryCentralPathObjective_apply, inner_sub_right]
  linarith only [terminal k]

private theorem left_bound :
    29/10 ≤ pathFollowingKappa τ * (2 * ((20 : ℕ):ℝ) + 1) *
      pathFollowingObjectiveNorm F start (path.y 20) (path.mem_domain 20) := by
  have hy : 12/5 ≤ path.y 20 := by
    change 12/5 ≤ (state 20).x
    have h := rising 20
    norm_num at h
    linarith
  rw [base_norm]
  push_cast
  nlinarith only [constants.2.2.2, hy,
    mul_nonneg (sub_nonneg.mpr constants.2.2.2) (sub_nonneg.mpr hy)]

/-- The original hypotheses impose no lower bound on the infimum of f.
For -log x the claimed estimate fails at k = 20 and N = 21. -/
theorem not_pathFollowingNormalizedPrefixPlusTerminal_ge_oddWeightObjectiveNorm_core
    : ¬ (∀ {dom : Set ℝ} {Mf : NNRealˣ} {f : ℝ → ℝ}
    [IsSelfConcordantOnWith dom (Mf : NNReal) f]
    [HasPositiveDefiniteHessianOn dom f]
    {τ : ℝ} (_hτ_nonneg : 0 ≤ τ) (_htau : τ ≤ 0.23) (y0 : dom)
    (process : SelfConcordantPathFollowingProcess f Mf y0 τ)
    (_centering :
      ∀ j : ℕ,
        satisfies_approximate_centering_condition f y0 (process.t j) (process.y j)
          (process.mem_domain j) Mf (pathFollowingCenteringBeta τ))
    (N : ℕ)
    (_hstage :
      ∀ j : ℕ, j ≤ N →
        1 / (2 * (Mf : ℝ)) ≤ λ[f; process.y j | process.mem_domain j])
    {k : ℕ} (_hk : k < N)
    (_hkappa_pos : 0 < pathFollowingKappa τ),
    letI : Fact (∀ x ∈ dom, ContDiffAt ℝ 2 f x) :=
      selfConcordant_contDiffAt_two (M := (Mf : NNReal))
    let prefixTerm : ℕ → ℝ := fun j ↦
      let tj1 := (process.t (j + 1) : ℝ)
      let ψj1 := auxiliaryCentralPathObjective f y0 tj1
      let δj := λ[ψj1; process.y j | process.mem_domain j]
      (Mf : ℝ) ^ (2 : ℕ) *
          (δj ^ (2 : ℕ) /
              (2 * (1 + (Mf : ℝ) * δj + (Mf : ℝ) ^ (2 : ℕ) * δj ^ (2 : ℕ))) +
            (Mf : ℝ) * δj ^ (3 : ℕ) /
              (2 * (1 + (Mf : ℝ) * δj) * (3 + 2 * (Mf : ℝ) * δj))) +
        (Mf : ℝ) ^ (2 : ℕ) *
          ((process.t (j + 1) : ℝ) *
            inner ℝ (∇ f (y0 : ℝ)) (process.y j - process.y (j + 1)))
    let tk := (process.t k : ℝ)
    let ψk := auxiliaryCentralPathObjective f y0 tk
    let terminalCurrentSurfacePackage : ℝ :=
      (Mf : ℝ) ^ (2 : ℕ) * (ψk (process.y k) - ψk (process.y (k + 1))) +
        (Mf : ℝ) ^ (2 : ℕ) * tk *
          inner ℝ (∇ f (y0 : ℝ)) (process.y k - process.y (k + 1))
    pathFollowingKappa τ * (2 * k + 1 : ℝ) * (Mf : ℝ) *
        pathFollowingObjectiveNorm f y0 (process.y k) (process.mem_domain k) ≤
      (Finset.range k).sum prefixTerm + terminalCurrentSurfacePackage) := by
  intro h
  have hc := h (Mf := 1) (f := F) (τ := τ) (by norm_num [τ]) (by norm_num [τ])
    start path centered 21 (fun j _ => stage j) (k := 20) (by decide)
    (by linarith only [constants.2.2.2])
  dsimp only at hc
  simp only [Units.val_one, NNReal.coe_one, one_pow, one_mul, mul_one, norm_shift] at hc
  have hb := left_bound.trans hc
  have hu := add_le_add sum_bound (last_bound 20)
  have hi : (29:ℝ) / 10 ≤ 12/5 + 1/10 := hb.trans hu
  norm_num at hi

end PathTail.LogPath
