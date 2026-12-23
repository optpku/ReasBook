/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Example
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Profiles

/-! # An interior point of a stationary chord can have a descent direction

We take the even subsequence of the unit-step example. The accepted chord
has two minimizing endpoints with zero endpoint slopes. At parameter 1/4
the gradient is nonzero even though all the original transport conditions hold.
-/

noncomputable section

namespace SunYuan.WolfeWells

open Filter Topology Module.End
local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-- The original prepared endpoint implication in dimension two. -/
def Prepared : Prop :=
  ∀ {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {ν : ℕ → ℕ} {x₀ p q dBar y : Point}
    {ρ σ γ a aSmall B u : ℝ} {β : ℕ}
    (_hD : IsOpen D)
    (_hC2 : ContDiffOn ℝ 2 f D)
    (_hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (_hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (_hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (_hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (_hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (_hνconst : ∀ n, backtrackingExponent (ν n) = β)
    (_hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (_hqStationary : q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (_hpPsd : HasPositiveSemidefiniteHessianAt f p)
    (_hqPsd : HasPositiveSemidefiniteHessianAt f q)
    (_hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (_ha_pos : 0 < a)
    (_ha_eq : a = γ ^ β)
    (_haSmall_pos : 0 < aSmall)
    (_haSmall_le : aSmall ≤ a)
    (_hdBar_norm : ‖dBar‖ = 1)
    (_hSmallRayMem :
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, p + (τ * aSmall) • dBar ∈ D)
    (_hAcceptedPathSlope :
      Tendsto
        (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) a)
        atTop
        (nhds 0))
    (_hpKernel : hessianAt f p dBar = 0)
    (_hEndpointProfile :
      let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
      ψ 0 = f p ∧ ψ 1 = f p ∧ deriv ψ 0 = 0 ∧ deriv ψ 1 = 0)
    (_hB_pos : 0 < B)
    (_hAcceptedProfileC2 :
      ContDiffOn ℝ 2 (LineSearch.profile f p (a • dBar)) (Set.Icc (0 : ℝ) (aSmall / a)))
    (_hAcceptedSecondDerivBound :
      ∀ v ∈ Set.Ioo (0 : ℝ) (aSmall / a),
        iteratedDeriv 2 (LineSearch.profile f p (a • dBar)) v ≤ B)
    (_hνmono : StrictMono ν)
    (_hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (_hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (_hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar))
    (_hAcceptedTransport :
      y ∈ D ∧
        DifferentiableAt ℝ (gradient f) y ∧
        deriv (LineSearch.profile f p (a • dBar)) u =
          inner ℝ (gradient f y) (a • dBar) ∧
        Tendsto
          (fun n ↦
            f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
          atTop
          (nhds (f y)) ∧
        Tendsto
          (fun n ↦
            gradient f
              (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
          atTop
          (nhds (gradient f y)) ∧
        Tendsto
          (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
          atTop
          (nhds ((deriv (LineSearch.profile f p (a • dBar)) u) / a))),
    ¬ ∃ s' d' : Point, IsDescentPairAt f y s' d'

theorem not_normalizedBadBranch_fixedAcceptedPointNoDescent_ofPreparedEndpointPackage :
    ¬ Prepared := by
  intro h
  let ν : ℕ → ℕ := fun k => 2*k
  have hm : StrictMono ν := by intro i j hij; dsimp [ν]; omega
  obtain ⟨hp,hs,hP,-⟩ := secondOrderStepRule_unit_cluster isOpen_univ smooth.contDiffOn
    (compact _) run least direction hm even_limit
  obtain ⟨hq,ht,hQ,-⟩ := secondOrderStepRule_unit_cluster isOpen_univ smooth.contDiffOn
    (compact _) run least direction (φ := fun k => 2*k+1) (by intro i j hij; dsimp; omega) odd_limit
  have hz : hessianAt f (W 0 0) (W 1 0) = 0 := by
    rw [hessian _ _ (by norm_num)]
    ext i
    fin_cases i <;> simp [W]
  have hd (k : ℕ) : d (ν k) = W 1 0 := by simp [d, ν, even_a]
  have hn : ‖W 1 0‖ = 1 := (hd 0).symm ▸ dir_norm (ν 0)
  have hds : Tendsto (d ∘ ν) atTop (𝓝 (W 1 0)) := by
    simp only [Function.comp_def, hd]
    exact tendsto_const_nhds
  have hss := (secondOrderStepRule_auxiliaryStep_tendsto_zero isOpen_univ smooth.contDiffOn
    (compact _) run.toIsBoundedNegativeCurvatureDirectionSequenceOn).comp hm.tendsto_atTop
  have htrial : Tendsto (fun k => negativeCurvatureSearchPath
      (x (ν k)) (s (ν k)) (d (ν k)) 1) atTop (𝓝 (W 1 0)) := by
    simp_rw [← step]
    exact odd_limit
  have hslope := secondOrderStepRule_fixedExponentAcceptedPathSlope_tendsto_zero
    isOpen_univ smooth.contDiffOn hq.1 ht htrial hss hds
  have htr : W 1 0 - W 0 0 = (1:ℝ) • W 1 0 := by
    ext i
    fin_cases i <;> simp [W]
  have hp' : W 0 0 ∈ negativeCurvatureStationaryPointsInLevelSet Set.univ f (x 0) := ⟨hp,hs⟩
  have hq' : W 1 0 ∈ negativeCurvatureStationaryPointsInLevelSet Set.univ f (x 0) := ⟨hq,ht⟩
  have hep := normalizedBadBranch_endpointRayProfileData isOpen_univ smooth.contDiffOn
    hp' hq' htr (by norm_num [f,r,W])
  have hprof : ContDiffOn ℝ 2 (LineSearch.profile f (W 0 0) ((1:ℝ) • W 1 0))
      (Set.Icc (0:ℝ) (1 / 1)) := by
    change ContDiffOn ℝ 2 (f ∘ fun t : ℝ => W 0 0 + t • ((1:ℝ) • W 1 0)) _
    exact (smooth.comp (contDiff_const.add (contDiff_id.smul_const _))).contDiffOn
  obtain ⟨B, hb, hbound⟩ := normalizedBadBranch_acceptedProfileSecondDerivBound
    (by norm_num : (0:ℝ) < 1 / 1) hprof
  have hmem : ∀ t ∈ Set.Icc (0:ℝ) 1, W 0 0 + (t * 1) • W 1 0 ∈ (Set.univ : Set Point) :=
    fun _ _ => Set.mem_univ _
  have hy := normalizedBadBranch_fixedAcceptedPointTransportPackage
    (x := x) (s := s) (d := d) (ν := ν) (a := 1) (u := 1/4)
    isOpen_univ smooth.contDiffOn zero_lt_one zero_lt_one hmem (by constructor <;> norm_num)
    even_limit hss hds
  have hbad := h (ν := ν) (β := 0) (u := 1/4) isOpen_univ smooth.contDiffOn
    (compact _) run backtrack least direction (fun _ => rfl) hp' hq' hP hQ
    (by constructor <;> norm_num) zero_lt_one (pow_zero _).symm zero_lt_one le_rfl
    hn hmem hslope hz hep hb hprof hbound hm even_limit hss hds hy
  have he := gradient_eq_zero_of_not_exists_descentPairAt hy.2.1 hbad
  rw [gradient_formula] at he
  have hc := congrArg (fun z => z 0) he
  norm_num [W, g₁, r] at hc

end SunYuan.WolfeWells
