/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.Block

/-! # A genuine periodic-restart run with period equal to the dimension -/

noncomputable section

namespace TwoStepRestart

def seq : ℕ → State := Nat.rec initial (fun _ A => (block A).next)

theorem seq_succ (j : ℕ) : seq (j+1) = (block (seq j)).next := rfl

def X (i : ℕ) := if i%2=0 then (seq (i/2)).x else (block (seq (i/2))).mid.y

def D (i : ℕ) := if i%2=0 then -G (X i) else (block (seq (i/2))).mid.d

def step (i : ℕ) := if i%2=0 then (block (seq (i/2))).mid.a else (block (seq (i/2))).b

theorem X_even (j : ℕ) : X (2*j) = (seq j).x := by
  simp [X, show 2*j/2 = j by omega]

theorem X_odd (j : ℕ) : X (2*j+1) = (block (seq j)).mid.y := by
  rw [X, if_neg (by omega), show (2*j+1)/2 = j by omega]

theorem D_even (j : ℕ) : D (2*j) = -G (X (2*j)) := by simp [D]

theorem D_odd (j : ℕ) : D (2*j+1) = (block (seq j)).mid.d := by
  rw [D, if_neg (by omega), show (2*j+1)/2 = j by omega]

theorem step_even (j : ℕ) : step (2*j) = (block (seq j)).mid.a := by
  rw [step, if_pos (by omega), show 2*j/2 = j by omega]

theorem step_odd (j : ℕ) : step (2*j+1) = (block (seq j)).b := by
  rw [step, if_neg (by omega), show (2*j+1)/2 = j by omega]

theorem descent (k : ℕ) : inner ℝ (G (X k)) (D k) < 0 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [D_even, X_even]
    exact (seq j).descent
  · rw [D_odd, X_odd]
    exact (block (seq j)).mid.descent

theorem nz (k : ℕ) : G (X k) ≠ 0 := by
  intro h
  have hd := descent k
  rw [h, inner_zero_left] at hd
  exact lt_irrefl _ hd

theorem line (k : ℕ) : IsExactLineSearchStepOnNonnegativeRay f (X k) (D k) (step k) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [step_even, D_even, X_even]
    exact (block (seq j)).mid.exact_a
  · rw [step_odd, D_odd, X_odd]
    exact (block (seq j)).exact_b

theorem unique (k : ℕ) : 0 < step k ∧
    ∀ b, IsExactLineSearchStepOnNonnegativeRay f (X k) (D k) b → b = step k := by
  obtain ⟨a, ha, _, _, hu⟩ := search (descent k)
  rw [hu _ (line k)]
  exact ⟨ha,hu⟩

theorem update (k : ℕ) : X (k+1) = X k + step k • D k := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [step_even, D_even, X_even, X_odd]
    exact (block (seq j)).mid.update
  · rw [show 2*j+1+1 = 2*(j+1) by omega, X_even, step_odd, D_odd, X_odd, seq_succ]
    exact (block (seq j)).update

theorem cont (w : ℝ) (k : ℕ) (hk : ¬2 ∣ (k+1)) :
    ConjugateGradientRun.weightedCandidate w (G (X k)) (G (X (k+1))) (D k) = D (k+1) := by
  have he : k = 2*(k/2) := by omega
  rw [he, D_even, X_even, X_odd, D_odd]
  exact (block (seq (k/2))).mid.direction w

def run : ConjugateGradientRun V f where
  x0 := X 0
  x := X
  g := fun k => G (X k)
  d := D
  α := step
  x_zero := rfl
  hasGradientAt k := by
    rw [← grad]
    exact (smooth.differentiable (by norm_num) _).hasGradientAt

theorem assumptions (w : ℝ) : run.HasRestartRateAssumptions 2 w := by
  refine ⟨⟨core _ _, ⟨by decide, fun k h => (nz k h).elim, fun k _ => line k,
    fun k _ => update k, ?_, ?_, ?_⟩⟩, le_rfl⟩
  · intro k
    rw [Nat.mul_comm]
    exact D_even k
  · intro k _ _ hk ht
    change 0 < dotProduct
      (ConjugateGradientRun.weightedCandidate w (G (X k)) (G (X (k+1))) (D k)) (G (X (k+1))) at ht
    rw [cont w k hk] at ht
    have hd := descent (k+1)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hd
    simp only [star_trivial] at hd
    exact (not_lt_of_ge hd.le ht).elim
  · exact fun k _ _ hk _ => (cont w k hk).symm

theorem point {w : ℝ} (h : run.HasSourceRestartRateAssumptions 2 w) :
    run.restartRatePoint 2 h = 0 :=
  (restartStationaryPoint_isUniqueGlobalMinimizer (core run.x0 run.x) station).2.2 _
    (run.restartRatePoint_spec 2 h).isMinOn

end TwoStepRestart
