/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.Tail

/-!
# Nesterov (4.2.77), non-degenerate second-order problems

The estimate (4.2.56) counts calls in blocks (4.2.54). Region (4.2.60)
refers to ordinary cubic regularization (4.2.33). We combine these two
algorithms explicitly. We check the rate of each accelerated block on a finite prefix.
The period and the local method are unchanged.

The last iterate of every block is the starting point of the next one.
We count individual cubic steps, including integer roundings. The bound
also covers an initial solution and a logarithm with nonpositive value.
-/

noncomputable section

open scoped ConstrainedArgmin Gradient DegreeConditioning FunctionClasses

universe u

namespace NondegenerateCubic

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} {s : ℝ}

/-- An accelerated restart phase of `k` blocks followed by pure cubic steps. -/
def path (m : Family f s) (z : E) (k n : ℕ) : E :=
  if n < k * period f then m (blocks m z (n / period f)) (n % period f)
  else (pureStep m)^[n - k * period f] (blocks m z k)

@[simp] theorem path_zero (m : Family f s) (z : E) (k : ℕ) : path m z k 0 = z := by
  unfold path
  split_ifs with h
  · simp [AcceleratedCubicNewtonMethod.x_zero]
  obtain h' | h' := Nat.eq_zero_or_pos k
  · simp [h']
  have hp : period f = 0 := by
    by_contra hn
    exact h (Nat.mul_pos h' (Nat.pos_of_ne_zero hn))
  have he (n : ℕ) : blocks m z n = z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [blocks_succ, hp, AcceleratedCubicNewtonMethod.x_zero, ih]
  simp [he]

@[simp] theorem path_tail (m : Family f s) (z : E) (k j : ℕ) :
    path m z k (k * period f + j) = (pureStep m)^[j] (blocks m z k) := by
  simp [path]

@[simp] theorem path_switch (m : Family f s) (z : E) (k : ℕ) :
    path m z k (k * period f) = blocks m z k := by
  simpa using path_tail m z k 0

theorem path_quadratic (hmin : IsMinOn f Set.univ xStar) (m : Family f s) (z : E)
    (k : ℕ) (hr : (L[3](f) : ℝ) * ‖blocks m z k - xStar‖ ≤ σ[2](f)) :
    HasQuadraticConvergenceFrom (path m z k) xStar (k * period f) := by
  obtain ⟨c, hc, ht, _, hb⟩ := pure_tail hmin m hr
  refine ⟨c, hc, ?_, Nat.zero_le _, ?_⟩
  · apply (Filter.tendsto_add_atTop_iff_nat (k * period f)).mp
    simpa only [Nat.add_comm _ (k * period f), path_tail] using! ht
  · intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [Nat.add_assoc, path_tail, Nat.sub_zero] using hb (Nat.zero_le j)

/-- Complexity in individual cubic steps. -/
def entryBound (f : E → ℝ) [f ∈ 𝓕₂₃] (z xStar : E) : ℝ :=
  6 * ((L[3](f) : ℝ) / σ[3](f)) ^ (1 / 3 : ℝ) *
    (2 + max 0 (Real.log ((L[3](f) : ℝ) / σ[2](f) * ‖z - xStar‖) / Real.log (10 / 9)))

end NondegenerateCubic

open NondegenerateCubic

/-- Text 4.2.22. There is a block boundary satisfying the gap threshold
of (4.2.60), the complexity of (4.2.77) and quadratic convergence of the
subsequent pure cubic steps. -/
theorem acceleratedCubicNewton_enters_quadratic_convergence_region_of_test
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {s : ℝ} (m : Family f s) (z : E)
    (ht : tested m z xStar) :
    ∃ k : ℕ, ((k * period f : ℕ) : ℝ) ≤ entryBound f z xStar ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (path m z k (k * period f)) - f xStar) ≤ σ[2](f) ^ 3 ∧
      HasQuadraticConvergenceFrom (path m z k) xStar (k * period f) := by
  obtain ⟨k, hk, hr, hg⟩ := entry_of_test hmin m z ht
  refine ⟨k, ?_, by simpa only [path_switch] using hg, path_quadratic hmin m z k hr⟩
  rw [Nat.cast_mul, mul_comm, entryBound]
  exact mul_le_mul (block_bounds hmin m).2.1 hk (by positivity)
    ((Nat.cast_nonneg (α := ℝ) _).trans (block_bounds hmin m).2.1)

/-- A fixed range of weights works independently of the data. -/
theorem acceleratedCubicNewton_enters_quadratic_convergence_region_of_parameter
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {s : ℝ} (m : Family f s) (z : E)
    (hlo : 1 + Real.sqrt 2 / 2 ≤ s) (hhi : s ≤ 19 / 9) :
    ∃ k : ℕ, ((k * period f : ℕ) : ℝ) ≤ entryBound f z xStar ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (path m z k (k * period f)) - f xStar) ≤ σ[2](f) ^ 3 ∧
      HasQuadraticConvergenceFrom (path m z k) xStar (k * period f) :=
  acceleratedCubicNewton_enters_quadratic_convergence_region_of_test hmin m z
    (fun j _ => (m (blocks m z j)).blockTest_uniform hlo hhi _)

/-- The unmodified estimate sequence is sufficient for this range of
degree-three condition numbers. This includes the ceiling in the period. -/
theorem acceleratedCubicNewton_enters_quadratic_convergence_region_original
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    (m : Family f 1) (z : E)
    (hc : Real.exp 1 * (L[3](f) : ℝ) ≤ 343/3 * σ[3](f)) :
    ∃ k : ℕ, ((k * period f : ℕ) : ℝ) ≤ entryBound f z xStar ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (path m z k (k * period f)) - f xStar) ≤ σ[2](f) ^ 3 ∧
      HasQuadraticConvergenceFrom (path m z k) xStar (k * period f) := by
  have hσ := (IsInFunctionClassF23.sigma_pos (inferInstance : f ∈ 𝓕₂₃)).2
  have hp : period f ≤ 14 := by
    apply AcceleratedCubic.block_length_le hσ (NNReal.coe_nonneg L[3](f)) rfl
    push_cast
    linarith
  exact acceleratedCubicNewton_enters_quadratic_convergence_region_of_test hmin m z
    (fun _ _ => Or.inl ⟨rfl, Or.inl hp⟩)

/-- Direction tests apply to the finite prefix of complete periods only. -/
theorem acceleratedCubicNewton_enters_quadratic_convergence_region_turns
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    (m : Family f 1) (z : E)
    (ht : ∀ j : ℕ, (j : ℝ) ≤ 1 + max 0 (Real.log
      ((L[3](f) : ℝ) / σ[2](f) * ‖z - xStar‖) / Real.log (10 / 9)) →
      (m (blocks m z j)).turns (period f)) :
    ∃ k : ℕ, ((k * period f : ℕ) : ℝ) ≤ entryBound f z xStar ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (path m z k (k * period f)) - f xStar) ≤ σ[2](f) ^ 3 ∧
      HasQuadraticConvergenceFrom (path m z k) xStar (k * period f) :=
  acceleratedCubicNewton_enters_quadratic_convergence_region_of_test hmin m z
    (fun j hj => (m (blocks m z j)).blockTest_turns
      (HasUniformConvexityParameterOfDegree.convexOn_univ (f := f) (p := 2)) (ht j hj))

/-- Original weight in dimension one, with no upper bound on the period. -/
theorem acceleratedCubicNewton_enters_quadratic_convergence_region_one_dimension
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    (m : Family f 1) (z : E)
    (hd : Module.finrank ℝ E = 1) :
    ∃ k : ℕ, ((k * period f : ℕ) : ℝ) ≤ entryBound f z xStar ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (path m z k (k * period f)) - f xStar) ≤ σ[2](f) ^ 3 ∧
      HasQuadraticConvergenceFrom (path m z k) xStar (k * period f) :=
  acceleratedCubicNewton_enters_quadratic_convergence_region_of_test hmin m z
    (fun j _ => (m (blocks m z j)).blockTest_one_dimension hd _)

/-- A single invariant line at the start is inherited by every block. -/
theorem acceleratedCubicNewton_enters_quadratic_convergence_region_invariant_line
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    (m : Family f 1) (z : E)
    {u : E} (ha : AcceleratedCubic.Line.Axis f z u) :
    ∃ k : ℕ, ((k * period f : ℕ) : ℝ) ≤ entryBound f z xStar ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (path m z k (k * period f)) - f xStar) ≤ σ[2](f) ^ 3 ∧
      HasQuadraticConvergenceFrom (path m z k) xStar (k * period f) := by
  have hσ := (IsInFunctionClassF23.sigma_pos (inferInstance : f ∈ 𝓕₂₃)).2
  have hL : 0 < (L[3](f) : ℝ) :=
    lt_of_lt_of_le (by positivity) (twice_sigma_le hmin (m z).objective_mem)
  have hc := HasUniformConvexityParameterOfDegree.convexOn_univ (f := f) (p := 2)
  have h (j : ℕ) : AcceleratedCubic.Line.Axis f (blocks m z j) u := by
    induction j with
    | zero => simpa only [blocks_zero] using ha
    | succ j ih =>
      rw [blocks_succ]
      exact (m _).line_restart hc hL ih _
  exact acceleratedCubicNewton_enters_quadratic_convergence_region_of_test hmin m z
    (fun j _ => (m (blocks m z j)).blockTest_invariant_line (h j) _)

/-- Compatibility statement using the doubled weight. -/
theorem acceleratedCubicNewton_enters_quadratic_convergence_region
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    (m : Family f) (z : E) :
    ∃ k : ℕ, ((k * period f : ℕ) : ℝ) ≤ entryBound f z xStar ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (path m z k (k * period f)) - f xStar) ≤ σ[2](f) ^ 3 ∧
      HasQuadraticConvergenceFrom (path m z k) xStar (k * period f) :=
  acceleratedCubicNewton_enters_quadratic_convergence_region_of_test hmin m z
    (fun j _ => (m (blocks m z j)).blockTest_two _)
