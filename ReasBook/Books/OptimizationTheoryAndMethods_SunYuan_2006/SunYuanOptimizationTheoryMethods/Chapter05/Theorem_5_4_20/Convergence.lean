/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15

noncomputable section

open Filter

section Chapter05Theorem5420Convergence

variable {n : ℕ}

/-- A small initial DFP pair `(x0, B0)` satisfies the superlinear refinement of
Chapter05 Theorem 5.4.15 when it already has the canonical small-start linear-convergence owner
and, in addition, every DFP Hessian run with the same initial data converges to `xStar`
superlinearly. -/
class DFPSmallStartSuperlinearConvergence
    (D : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : outParam (EuclideanSpace ℝ (Fin n))) (x0 : EuclideanSpace ℝ (Fin n))
    (B0 : Matrix (Fin n) (Fin n) ℝ) :
    Prop extends DFPSmallStartConvergence D f xStar x0 B0 where
  superlinear :
    ∀ A : DFPHessianIteration D f, A.x0 = x0 → A.B0 = B0 → HasSuperlinearConvergenceTo A xStar

namespace DFPSmallStartSuperlinearConvergence

/-- The DFP small-start superlinear owner unfolds to existence of a Hessian-side DFP run with
the prescribed initial data and the universal superlinear-convergence conclusion for every such
run. -/
theorem to_exists_and_forall
    {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (h : DFPSmallStartSuperlinearConvergence D f xStar x0 B0) :
    (∃ A : DFPHessianIteration D f,
      A.x0 = x0 ∧
      A.B0 = B0 ∧
      HasSuperlinearConvergenceTo A xStar) ∧
      ∀ A : DFPHessianIteration D f,
        A.x0 = x0 →
        A.B0 = B0 →
        HasSuperlinearConvergenceTo A xStar := by
  rcases h.exists_run with ⟨A, hx0, hB0, _⟩
  exact ⟨⟨A, hx0, hB0, h.superlinear A hx0 hB0⟩, h.superlinear⟩

end DFPSmallStartSuperlinearConvergence

namespace Chapter05Theorem5420Convergence

/-- Helper for Chapter05 Theorem 5.4.20: the scalar estimate
`√(1 - t) ≤ 1 - t / 2` on `0 ≤ t ≤ 1` is the tail-normalization step that turns the local DFP
contraction inequality into a telescope-friendly linear decrement. -/
lemma sqrtOneSub_le_oneSubHalf
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (1 - t) ≤ 1 - t / 2 := by
  -- Compare the square-root term against the affine upper barrier by squaring once.
  exact (Real.sqrt_le_iff).2 <| by
    constructor
    · nlinarith
    · nlinarith

/-- Helper for Chapter05 Theorem 5.4.20: the source control sequence
`dfpSigma (x k) (x (k + 1)) xStar` is summable once the distance-to-`xStar` sequence is
summable. -/
lemma dfpSigma_summable_of_summableErrorNorm
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_sum : Summable (fun k ↦ ‖x k - xStar‖)) :
    Summable (fun k ↦ dfpSigma (x k) (x (k + 1)) xStar) := by
  have hShift :
      Summable (fun k ↦ ‖x (k + 1) - xStar‖) := by
    simpa using (summable_nat_add_iff 1).2 hx_sum
  have hMajorant :
      Summable (fun k ↦ ‖x k - xStar‖ + ‖x (k + 1) - xStar‖) := by
    exact hx_sum.add hShift
  -- Bound the local `max` profile by the sum of the two consecutive endpoint errors.
  refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [dfpSigma]; positivity) ?_ hMajorant
  intro k
  dsimp [dfpSigma]
  refine max_le_iff.mpr ?_
  constructor
  · linarith [norm_nonneg (x (k + 1) - xStar)]
  · linarith [norm_nonneg (x k - xStar)]

/-- Helper for Chapter05 Theorem 5.4.20: a nonnegative scalar recurrence of the form
`a (k + 1) ≤ (1 + u k) * a k + v k` with summable nonnegative coefficients keeps `a` uniformly
bounded. -/
lemma dfpWeightedErrorBounded_ofSigmaRecurrence
    {a u v : ℕ → ℝ}
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a n)
    (hu_nonneg : ∀ n : ℕ, 0 ≤ u n)
    (hv_nonneg : ∀ n : ℕ, 0 ≤ v n)
    (hrec : ∀ n : ℕ, a (n + 1) ≤ (1 + u n) * a n + v n)
    (hu_sum : Summable u)
    (hv_sum : Summable v) :
    ∃ M : ℝ, ∀ n : ℕ, a n ≤ M := by
  let p : ℕ → ℝ := fun n ↦ ∏ i ∈ Finset.range n, (1 + u i)
  have hp_one_le : ∀ n : ℕ, 1 ≤ p n := by
    intro n
    induction n with
    | zero =>
        simp [p]
    | succ n ih =>
        simp [p, Finset.prod_range_succ, ih]
        nlinarith [ih, hu_nonneg n]
  have hp_partial_exp : ∀ n : ℕ, p n ≤ Real.exp (∑ i ∈ Finset.range n, u i) := by
    intro n
    induction n with
    | zero =>
        simp [p]
    | succ n ih =>
        simp [p, Finset.prod_range_succ, Finset.sum_range_succ, ih]
        have hu_exp : 1 + u n ≤ Real.exp (u n) := by
          simpa [add_comm] using Real.add_one_le_exp (u n)
        have hexp_nonneg : 0 ≤ Real.exp (∑ i ∈ Finset.range n, u i) := le_of_lt (Real.exp_pos _)
        have hone_nonneg : 0 ≤ 1 + u n := by
          linarith [hu_nonneg n]
        calc
          p n * (1 + u n) ≤ Real.exp (∑ i ∈ Finset.range n, u i) * Real.exp (u n) := by
            exact mul_le_mul ih hu_exp hone_nonneg hexp_nonneg
          _ = Real.exp (∑ i ∈ Finset.range n, u i + u n) := by
                rw [Real.exp_add]
  have hp_uniform : ∀ n : ℕ, p n ≤ Real.exp (∑' i : ℕ, u i) := by
    intro n
    calc
      p n ≤ Real.exp (∑ i ∈ Finset.range n, u i) := hp_partial_exp n
      _ ≤ Real.exp (∑' i : ℕ, u i) := by
            refine Real.exp_le_exp.mpr ?_
            exact Summable.sum_le_tsum _ (fun i _ ↦ hu_nonneg i) hu_sum
  have hbound :
      ∀ n : ℕ,
        a n ≤ p n * (a 0 + ∑ i ∈ Finset.range n, v i) := by
    intro n
    induction n with
    | zero =>
        simp [p]
    | succ n ih =>
        have hpn1_ge_one : 1 ≤ p (n + 1) := hp_one_le (n + 1)
        have hone_nonneg : 0 ≤ 1 + u n := by
          linarith [hu_nonneg n]
        have hv_term :
            v n ≤ p (n + 1) * v n := by
          simpa using mul_le_mul_of_nonneg_right hpn1_ge_one (hv_nonneg n)
        -- Insert the recurrence once, then absorb the forcing term into the same product bound.
        calc
          a (n + 1) ≤ (1 + u n) * a n + v n := hrec n
          _ ≤ (1 + u n) * (p n * (a 0 + ∑ i ∈ Finset.range n, v i)) + v n := by
                gcongr
          _ = p (n + 1) * (a 0 + ∑ i ∈ Finset.range n, v i) + v n := by
                simp [p, Finset.prod_range_succ, mul_assoc, mul_left_comm, mul_comm]
          _ ≤ p (n + 1) * (a 0 + ∑ i ∈ Finset.range n, v i) + p (n + 1) * v n := by
                simpa [add_comm, add_left_comm, add_assoc] using
                  add_le_add_left hv_term (p (n + 1) * (a 0 + ∑ i ∈ Finset.range n, v i))
          _ = p (n + 1) * (a 0 + ∑ i ∈ Finset.range (n + 1), v i) := by
                rw [Finset.sum_range_succ]
                ring
  refine ⟨Real.exp (∑' i : ℕ, u i) * (a 0 + ∑' i : ℕ, v i), ?_⟩
  intro n
  have hsum_le :
      ∑ i ∈ Finset.range n, v i ≤ ∑' i : ℕ, v i := by
    exact Summable.sum_le_tsum _ (fun i _ ↦ hv_nonneg i) hv_sum
  have hsum_nonneg : 0 ≤ a 0 + ∑ i ∈ Finset.range n, v i := by
    exact add_nonneg (ha_nonneg 0) (Finset.sum_nonneg fun i _ ↦ hv_nonneg i)
  calc
    a n ≤ p n * (a 0 + ∑ i ∈ Finset.range n, v i) := hbound n
    _ ≤ Real.exp (∑' i : ℕ, u i) * (a 0 + ∑ i ∈ Finset.range n, v i) := by
          exact mul_le_mul_of_nonneg_right (hp_uniform n) hsum_nonneg
    _ ≤ Real.exp (∑' i : ℕ, u i) * (a 0 + ∑' i : ℕ, v i) := by
          have hsum_le' :
              a 0 + ∑ i ∈ Finset.range n, v i ≤ a 0 + ∑' i : ℕ, v i := by
            simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hsum_le (a 0)
          exact mul_le_mul_of_nonneg_left hsum_le' (le_of_lt (Real.exp_pos _))

/-- Helper for Chapter05 Theorem 5.4.20: a nonnegative scalar sequence is summable when it is
eventually bounded by a summable majorant plus a telescoping correction `ψₖ - ψₖ₊₁` with
`ψₖ ≥ 0`. -/
theorem summable_of_nonneg_of_eventually_le_add_telescoping
    (delta psi bad major : ℕ → ℝ)
    (hDeltaNonneg : ∀ n : ℕ, 0 ≤ delta n)
    (hPsiNonneg : ∀ n : ℕ, 0 ≤ psi n)
    (hStep : ∀ n : ℕ, delta n = bad n + (psi n - psi (n + 1)))
    (hBadTail : ∀ᶠ n in atTop, bad n ≤ major n)
    (hMajorNonneg : ∀ n : ℕ, 0 ≤ major n)
    (hMajorSummable : Summable major) :
    Summable delta := by
  rcases (eventually_atTop.mp hBadTail) with ⟨K, hK⟩
  have hPsiTelescoping :
      ∀ N : ℕ, K ≤ N →
        (Finset.Ico K N).sum (fun i ↦ psi i - psi (i + 1)) = psi K - psi N := by
    intro N hKN
    induction N with
    | zero =>
        have hK0 : K = 0 := by omega
        subst hK0
        simp
    | succ N ih =>
        by_cases hKN' : K ≤ N
        · calc
            (Finset.Ico K (N + 1)).sum (fun i ↦ psi i - psi (i + 1))
                = (Finset.Ico K N).sum (fun i ↦ psi i - psi (i + 1)) + (psi N - psi (N + 1)) := by
                    rw [Finset.sum_Ico_succ_top hKN']
            _ = psi K - psi (N + 1) := by
                  rw [ih hKN']
                  ring
        · have hKS : K = N + 1 := by omega
          subst hKS
          simp
  have hDeltaIcoBound :
      ∀ N : ℕ, K ≤ N →
        (Finset.Ico K N).sum delta ≤ psi K + ∑' i, major i := by
    intro N hKN
    have hDecomp :
        (Finset.Ico K N).sum delta =
          (Finset.Ico K N).sum bad + (psi K - psi N) := by
      calc
        (Finset.Ico K N).sum delta
            = (Finset.Ico K N).sum (fun i ↦ bad i + (psi i - psi (i + 1))) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                rw [hStep i]
        _ =
            (Finset.Ico K N).sum bad +
              (Finset.Ico K N).sum (fun i ↦ psi i - psi (i + 1)) := by
                rw [Finset.sum_add_distrib]
        _ = (Finset.Ico K N).sum bad + (psi K - psi N) := by
              rw [hPsiTelescoping N hKN]
    have hBadIco :
        (Finset.Ico K N).sum bad ≤ (Finset.Ico K N).sum major := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact hK i (Finset.mem_Ico.mp hi).1
    calc
      (Finset.Ico K N).sum delta
          = (Finset.Ico K N).sum bad + (psi K - psi N) := hDecomp
      _ ≤ (Finset.Ico K N).sum major + (psi K - psi N) := by
            gcongr
      _ ≤ psi K + (Finset.Ico K N).sum major := by
            nlinarith [hPsiNonneg N]
      _ ≤ psi K + ∑' i, major i := by
            have hMajorIco :
                (Finset.Ico K N).sum major ≤ ∑' i, major i := by
              exact hMajorSummable.sum_le_tsum (Finset.Ico K N) fun _ _ ↦ hMajorNonneg _
            nlinarith
  let bound : ℝ := (Finset.range K).sum delta + (psi K + ∑' i, major i)
  have hDeltaRangeBound :
      ∀ N : ℕ, (Finset.range N).sum delta ≤ bound := by
    intro N
    by_cases hKN : K ≤ N
    · calc
        (Finset.range N).sum delta
            = (Finset.range K).sum delta + (Finset.Ico K N).sum delta := by
                symm
                exact Finset.sum_range_add_sum_Ico delta hKN
        _ ≤ (Finset.range K).sum delta + (psi K + ∑' i, major i) := by
              gcongr
              exact hDeltaIcoBound N hKN
        _ = bound := by
              rfl
    · have hNK : N ≤ K := le_of_not_ge hKN
      have hPrefix :
          (Finset.range N).sum delta ≤ (Finset.range K).sum delta := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hNK)
          (fun i _hi _hi' ↦ hDeltaNonneg i)
      have hBoundNonneg :
          (Finset.range K).sum delta ≤ bound := by
        dsimp [bound]
        have hTsumNonneg : 0 ≤ ∑' i, major i := by
          exact tsum_nonneg hMajorNonneg
        nlinarith [hPsiNonneg K, hTsumNonneg]
      exact hPrefix.trans hBoundNonneg
  exact summable_of_sum_range_le hDeltaNonneg hDeltaRangeBound

end Chapter05Theorem5420Convergence

end Chapter05Theorem5420Convergence
