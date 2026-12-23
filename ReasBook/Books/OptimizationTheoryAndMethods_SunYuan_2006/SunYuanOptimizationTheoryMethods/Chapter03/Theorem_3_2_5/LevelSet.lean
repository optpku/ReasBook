/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_4
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_5

/-!
# Sun–Yuan 3.2.5, pp. 134–135

The lower bound is imposed on every level as in (3.2.12). The entire initial
level, including its limit points, must be in the open differentiability domain.
Then boundedness, compactness and the upper bound (3.2.15) follow from the data.
-/

open Filter Topology
open scoped Gradient RealInnerProductSpace

section

variable {n : ℕ}
variable {D : Set (EuclideanSpace ℝ (Fin n))} {f : (EuclideanSpace ℝ (Fin n)) → ℝ}

/-- Both conclusions of 3.2.5, allowing inexact line searches. The finite
variant uses a constant continuation from the first stopping point. -/
theorem newtonLineSearch_convergence_of_levelHessian
    {x₀ : (EuclideanSpace ℝ (Fin n))} {ε : ℝ} {x g d : ℕ → (EuclideanSpace ℝ (Fin n))} {α : ℕ → ℝ} {G : ℕ → (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))}
    (hs : IsNewtonLineSearchSequence f ε x₀ x g d α G)
    (ho : IsOpen D) (hc : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hl : ∀ z ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f z m)
    (hd : closure (lowerLevelSetOn Set.univ f x₀) ⊆ D) (he : ε = 0)
    (hr : IsFiniteNewtonLineSearchSequence ε x g ∨ NewtonLineSearchDoesNotTerminate ε g)
    (hdecr : SatisfiesNewtonLineSearchDecrease f ε x g d) :
    Tendsto (fun k => ‖∇ f (x k)‖) atTop (𝓝 0) ∧
    ∃ z, Tendsto x atTop (𝓝 z) ∧ z ∈ D ∧ ∀ y, IsMinOn f Set.univ y ↔ y = z := by
  let L := lowerLevelSetOn Set.univ f x₀
  have sub : L ⊆ D := subset_closure.trans hd
  have hx : x₀ ∈ D := sub (self_mem_lowerLevelSetOn _ _ (Set.mem_univ x₀))
  have conv : Convex ℝ L :=
    initialLowerLevelSet_convex_of_theoremWideLowerLevelHessian x₀ ho hc hf hl sub
  have bd : Bornology.IsBounded L :=
    initialLowerLevelSet_bounded_of_anchorLowerHessian x₀ hx ho hc hf hl sub conv
  have cl : IsClosed L := by
    apply isClosed_of_closure_subset
    intro z hz
    refine (mem_lowerLevelSetOn _ _ _ _).mpr ⟨Set.mem_univ _, ?_⟩
    exact ContinuousWithinAt.closure_le (g := fun _ => f x₀) hz
      ((hf.continuousOn z (hd hz)).mono sub) continuousWithinAt_const
      (fun y hy => hy.2)
  have cp : IsCompact L := Metric.isCompact_iff_isClosed_bounded.mpr ⟨cl, bd⟩
  obtain ⟨m, hm, hmL⟩ := hl x₀ hx
  have low : HasLowerLevelHessianLowerBound Set.univ f x₀ m :=
    fun y hy => hmL y ⟨sub hy, hy.2⟩
  obtain ⟨C, hC⟩ := cp.exists_bound_of_continuousOn
    ((fderivGradient_continuousOnDomain_of_contDiffOn ho hf).mono sub)
  have high : HasLowerLevelHessianUpperBound Set.univ f x₀ (max 1 C) := by
    intro y hy u
    rw [← hessian_apply_inner, hessian_def, sq, ← mul_assoc]
    apply (real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((fderiv ℝ (∇ f) y).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hC _ hy).trans (le_max_right _ _)) (norm_nonneg _))
  have hlo : ∃ m > 0, HasLowerLevelHessianLowerBound Set.univ f x₀ m := ⟨m, hm, low⟩
  have hhi : ∃ M > 0, HasLowerLevelHessianUpperBound Set.univ f x₀ M :=
    ⟨_, zero_lt_one.trans_le (le_max_left _ _), high⟩
  exact ⟨newtonSequence_gradient_tendsto_zero hs ho hc hf hlo hhi sub conv he hr hdecr,
    newtonSequence_tendsto_minimizer hs ho hc hf hlo hhi sub conv cp he hr hdecr⟩

/-- For a run satisfying the decrease inequality at *every* index, a zero
gradient locks in the unique minimum, so no stopping convention is needed. -/
theorem NewtonMethodWithLineSearch.convergence_of_decrease
    (A : NewtonMethodWithLineSearch n f)
    (ho : IsOpen D) (hc : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hl : ∀ z ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f z m)
    (hd : closure (lowerLevelSetOn Set.univ f A.x0) ⊆ D) (he : A.ε = 0)
    (hdecr : ∃ η > 0, ∀ k, η * ((-⟪A.d k, A.g k⟫ / ‖A.d k‖)^2) ≤
      f (A k) - f (A (k+1))) :
    Tendsto (fun k => ‖∇ f (A k)‖) atTop (𝓝 0) ∧
    ∃ z, Tendsto A atTop (𝓝 z) ∧ z ∈ D ∧ ∀ y, IsMinOn f Set.univ y ↔ y = z := by
  have hs : IsNewtonLineSearchSequence f A.ε A.x0 A.x A.g A.d A.α A.G :=
    ⟨A.eps_nonneg, A.x_zero, A.hasGradientAt, A.hessian, A.linearSystem, A.update⟩
  obtain ⟨η, hη, h⟩ := hdecr
  refine newtonLineSearch_convergence_of_levelHessian hs ho hc hf hl hd he ?_
    ⟨η, hη, fun k _ => h k⟩
  classical
  by_cases hstop : ∃ k, NewtonLineSearchTerminatedAt A.ε A.g k
  · let k := Nat.find hstop
    have hk : NewtonLineSearchTerminatedAt A.ε A.g k := Nat.find_spec hstop
    refine Or.inl ⟨k, hk, fun j hj => Nat.find_min hstop hj, ?_⟩
    have hanti : Antitone (fun i => f (A i)) := by
      apply antitone_nat_of_succ_le
      intro i
      exact sub_nonneg.mp (le_trans (mul_nonneg hη.le (sq_nonneg _)) (h i))
    have hx (i : ℕ) : A i ∈ D := by
      apply hd
      apply subset_closure
      refine (mem_lowerLevelSetOn _ _ _ _).mpr ⟨Set.mem_univ _, ?_⟩
      simpa only [NewtonMethodWithLineSearch.coe_apply, A.x_zero] using hanti (Nat.zero_le i)
    have hgrad : ∇ f (A k) = 0 := by
      change ‖A.g k‖ ≤ A.ε at hk
      rw [NewtonMethodWithLineSearch.coe_apply, A.gradient_eq]
      exact norm_le_zero_iff.mp (hk.trans_eq he)
    have hsc := strictConvexOnDomain_of_theoremWideLowerLevelHessian ho hc hf hl
    have hmin : IsMinOn f D (A k) := by
      intro y hy
      have hdiff : DifferentiableOn ℝ f D := hf.differentiableOn (by norm_num)
      change f (A k) ≤ f y
      simpa only [hgrad, inner_zero_left, add_zero] using
        ge_gradient_inner_sub_of_convexOn ho hsc.convexOn hdiff (hx k) hy
    intro j hj
    exact hsc.eq_of_isMinOn (fun y hy => (hanti hj).trans (hmin hy)) hmin (hx j) (hx k)
  · exact Or.inr (not_exists.mp hstop)

/-- The membership premises are needed because `IsMinOn` only compares values. -/
theorem newtonSequence_minimizer_unique
    (ho : IsOpen D) (hc : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hl : ∀ z ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f z m)
    {y z : (EuclideanSpace ℝ (Fin n))} (hyD : y ∈ D) (hzD : z ∈ D)
    (hy : IsMinOn f D y) (hz : IsMinOn f D z) : y = z :=
  (strictConvexOnDomain_of_theoremWideLowerLevelHessian ho hc hf hl).eq_of_isMinOn hy hz hyD hzD

end
