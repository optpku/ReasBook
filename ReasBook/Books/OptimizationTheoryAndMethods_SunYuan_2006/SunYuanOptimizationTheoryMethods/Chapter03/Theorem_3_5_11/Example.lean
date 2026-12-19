/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Alternating

/-!
# A unit-direction counterexample to Sun–Yuan 3.5.11

The two subsequences approach distinct global minimizers. The chord
between them has length one and belongs to the Hessian kernel at each
endpoint. No smaller line-search exponents have been skipped.
-/

noncomputable section

namespace SunYuan.WolfeWells

open Filter Topology Module.End
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem even_a (k : ℕ) : a (2*k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, a, a, ih]; norm_num

theorem axis_limit {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ} (ha : ∀ k, a (φ k) = w) :
    Tendsto (x ∘ φ) atTop (𝓝 (W w 0)) := by
  have ht : Tendsto b atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hfun : x ∘ φ = fun k => W w 0 + b (φ k) • W 0 1 := by
    ext k i
    fin_cases i <;> simp [x, W, ha]
  rw [hfun]
  simpa using (tendsto_const_nhds (x := W w 0)).add ((ht.comp hφ.tendsto_atTop).smul
    (tendsto_const_nhds (x := W 0 1)))

theorem even_limit : Tendsto (fun k => x (2*k)) atTop (𝓝 (W 0 0)) :=
  axis_limit (φ := fun k => 2*k) (by intro i j hij; dsimp; omega) even_a

theorem odd_limit : Tendsto (fun k => x (2*k+1)) atTop (𝓝 (W 1 0)) :=
  axis_limit (φ := fun k => 2*k+1) (by intro i j hij; dsimp; omega) (fun i => by rw [a, even_a, sub_zero])

theorem global_min {t : ℝ} (ht : t * (t-1) = 0) : IsMinOn f Set.univ (W t 0) := by
  intro z _
  have hz : f (W t 0) = 0 := by simp [f, r, W, ht]
  rw [hz]
  change 0 ≤ f z
  unfold f
  positivity

theorem fails_separation (γ : ℝ) :
    ¬ SeparatesStationaryKernelChords Set.univ f (x 0) γ := by
  intro hsep
  obtain ⟨hp,hs,hP,-⟩ := secondOrderStepRule_unit_cluster isOpen_univ smooth.contDiffOn
    (compact _) run least direction (φ := fun k => 2*k) (by intro i j hij; dsimp; omega) even_limit
  obtain ⟨hq,ht,hQ,-⟩ := secondOrderStepRule_unit_cluster isOpen_univ smooth.contDiffOn
    (compact _) run least direction (φ := fun k => 2*k+1) (by intro i j hij; dsimp; omega) odd_limit
  have hz : hessianAt f (W 0 0) (W 1 0 - W 0 0) = 0 := by
    rw [hessian _ _ (by norm_num)]
    ext i
    fin_cases i <;> simp [W]
  have hn : ‖W 1 0 - W 0 0‖ = γ^0 := by
    rw [pow_zero, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    norm_num [W]
  have he := hsep _ ⟨hp,hs⟩ _ ⟨hq,ht⟩ hP hQ (by norm_num [f, r, W]) hz 0 hn
  have hc := congrArg (fun y : V => y 0) he
  norm_num [W] at hc

/-- Even the unit-direction strengthening with exact gradient steps, accepted first trials
and actual least eigenvectors does not imply convergence under finiteness alone. -/
theorem unit_counterexample :
    ContDiffOn ℝ 2 f Set.univ ∧ IsCompact (negativeCurvatureLevelSet Set.univ f (x 0)) ∧
    Set.Finite (negativeCurvatureStationaryPointsInLevelSet Set.univ f (x 0)) ∧
    IsNegativeCurvatureDirectionSequenceOn f Set.univ (x 0) x s d (fun _ => 1) (1/4) (1/2) ∧
    IsNegativeCurvatureLineSearchSequence f x s d (fun _ => 0) (x 0) (1/4) (1/2) ∧
    (∀ k, IsLeast {v : ℝ | HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) v}
      (μ k)) ∧ (∀ k, hessianAt f (x k) (d k) = μ k • d k) ∧
    (∀ k, μ k < 0) ∧ (∀ z, ¬ Tendsto x atTop (𝓝 z)) ∧
    IsMinOn f Set.univ (W 0 0) ∧ IsMinOn f Set.univ (W 1 0) ∧
    Tendsto (fun k => x (2*k)) atTop (𝓝 (W 0 0)) ∧
    Tendsto (fun k => x (2*k+1)) atTop (𝓝 (W 1 0)) ∧
    ¬ SeparatesStationaryKernelChords Set.univ f (x 0) (1/2) := by
  refine ⟨smooth.contDiffOn, compact _, finite _, run, backtrack, least, direction, ?_, no_limit,
    global_min (by norm_num), global_min (by norm_num), even_limit, odd_limit, fails_separation _⟩
  intro k
  unfold μ
  linarith [sq_pos_of_pos (b_pos k)]

end SunYuan.WolfeWells
