/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_16.HalfStep

/-! # The old Wolfe closing lemma fails on the half-step trajectory -/

open Filter Topology RestrictedBroydenAmbient
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace SunYuan.HalfStep

/-- The two clauses from the original local proof, specialized to dimension one. -/
def Closing : Prop :=
    ∀ (f : Point 1 → ℝ) (D : Set (Point 1))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f),
    (∀ {xBar uBar vBar gBar : Point 1} {t : ℕ → ℕ} {εg : ℝ},
      (_hStartLevel_local :
        lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε) →
      (_hB0_posDef : A.B0.PosDef) →
      StrictMono t →
      xBar ≠ h.xStar →
      Tendsto (fun i ↦ A (t i)) atTop (nhds xBar) →
      Tendsto (fun i ↦ (‖A.d (t i)‖)⁻¹ • A.d (t i)) atTop (nhds uBar) →
      Tendsto (fun i ↦ (‖A.g (t i)‖)⁻¹ • A.g (t i)) atTop (nhds vBar) →
      Tendsto (fun i ↦ A.g (t i)) atTop (nhds gBar) →
      gBar ≠ 0 →
      0 < εg →
      (∀ i : ℕ, εg ≤ ‖A.g (t i)‖) →
      False) ∧
    (∀ {s : ℕ → ℕ} {c : ℝ},
      (∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε) →
      Tendsto
        (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)
        atTop
        (nhds 0) →
      Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) →
      Tendsto (fun i ↦ ‖A.g (s i + 1)‖) atTop (nhds 0) →
      Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0) →
      (∀ i : ℕ, c ≤ ‖A.g (s i + 1)‖ / ‖A.g (s i)‖) →
      Tendsto
        (fun i ↦ ‖A.g (s i + 1)‖ / ‖A.g (s i)‖)
        atTop
        (nhds 0))

theorem not_restrictedBroyden_localWolfeClosingFrontierLocal : ¬ Closing := by
  intro h
  let v : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have hv : v ≠ 0 := by
    intro hh
    have hm := congrArg (fun y => y 0) hh
    norm_num [v] at hm
  let A := restricted v hv
  have hx := tends v
  have hy : Tendsto (fun i => X v (i+1)) atTop (𝓝 0) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun i => ‖X v i‖) atTop (𝓝 0) := by simpa using hx.norm
  have hn' : Tendsto (fun i => ‖X v (i+1)‖) atTop (𝓝 0) := by simpa using hy.norm
  have he (i : ℕ) :
      inner ℝ (gradient f (A i)) (A.d i) / ‖A.d i‖ = -‖X v i‖ := by
    rw [(grad _).gradient]
    change inner ℝ (X v i) (-(X v i)) / ‖-(X v i)‖ = _
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    have hp := norm_pos_iff.mpr (nonzero hv i)
    field_simp
  have hr (i : ℕ) : ‖A.g (i+1)‖ / ‖A.g i‖ = 1/2 := by
    change ‖X v (i+1)‖ / ‖X v i‖ = _
    rw [next, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have hp := norm_pos_iff.mpr (nonzero hv i)
    field_simp
  have hl : ∀ᶠ i in atTop, X v i ∈ Metric.ball 0 1 ∧ X v (i+1) ∈ Metric.ball 0 1 :=
    (hx.eventually (Metric.ball_mem_nhds _ one_pos)).and
      (hy.eventually (Metric.ball_mem_nhds _ one_pos))
  have hdir : Tendsto (fun i => inner ℝ (gradient f (A i)) (A.d i) / ‖A.d i‖)
      atTop (𝓝 0) := by
    simp_rw [he]
    simpa using hn.neg
  have hd : Tendsto (fun i => X v (i+1) - X v i) atTop (𝓝 0) := by
    simpa using hy.sub hx
  have ht := (h f Set.univ data A).2 (s := fun i => i) (c := 1/2)
    hl hdir hd hn' hn (fun i => (hr i).ge)
  simp_rw [hr] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this

end SunYuan.HalfStep
