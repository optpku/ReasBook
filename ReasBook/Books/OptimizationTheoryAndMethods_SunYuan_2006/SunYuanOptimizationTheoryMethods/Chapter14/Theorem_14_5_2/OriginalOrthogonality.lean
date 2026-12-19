/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_2

/-! # The long accepted steps of the original 14.5.2 run

In the original run the new subgradient was required to be orthogonal to
each retained direction. Consequently a short accepted step cannot increase
the objective. A long accepted step gives a fixed positive decrease. This
argument only concerns that older interface. The usual minimum-norm method
does not impose these orthogonality equations.
-/

noncomputable section

open Filter Chapter14

namespace SunYuan.OriginalConjugate

variable {n : ℕ}
local notation "Point" => Chapter14.Point n

def conjugateSubgradientDirectionCombination
    (subgradient : ℕ → Point)
    (activeSet : ℕ → Finset ℕ)
    (conjugateCoefficient : ℕ → ℕ → ℝ)
    (direction : ℕ → Point)
    (k : ℕ) : Point :=
  -subgradient k +
    Finset.sum ((activeSet k).erase k) (fun i ↦ conjugateCoefficient k i • direction i)

def SatisfiesConjugateSubgradientStepTwo
    (subgradient : ℕ → Point)
    (activeSet : ℕ → Finset ℕ)
    (conjugateCoefficient : ℕ → ℕ → ℝ)
    (direction : ℕ → Point)
    (k : ℕ) : Prop :=
  direction k =
      conjugateSubgradientDirectionCombination
        subgradient activeSet conjugateCoefficient direction k ∧
    ∀ i ∈ (activeSet k).erase k, inner ℝ (subgradient k) (direction i) = 0

structure ConjugateSubgradientMethod (n : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  subgradient : ℕ → EuclideanSpace ℝ (Fin n)
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  ε : ℝ
  η : ℝ
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  trialPoint : ℕ → EuclideanSpace ℝ (Fin n)
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  stepSize : ℕ → ℝ
  activeSet : ℕ → Finset ℕ
  conjugateCoefficient : ℕ → ℕ → ℝ
  m₂_pos : 0 < m₂
  m₂_lt_m₁ : m₂ < m₁
  m₁_lt_one_half : m₁ < 1 / 2
  m₃_pos : 0 < m₃
  m₃_lt_one : m₃ < 1
  ε_pos : 0 < ε
  η_pos : 0 < η
  iterate_one : iterate 1 = initialPoint
  subgradient_one_mem : IsSubgradientAt objective initialPoint (subgradient 1)
  activeSet_one : activeSet 1 = ({1} : Finset ℕ)
  direction_one : direction 1 = -subgradient 1
  stepTwoSpec :
    ∀ k, 1 < k →
      SatisfiesConjugateSubgradientStepTwo
        subgradient
        activeSet
        conjugateCoefficient
        direction
        k
  trialStep :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      IsConjugateSubgradientTrialStep
        objective
        (iterate k)
        (trialPoint k)
        (direction k)
        (stepSize k)
        m₂
        m₃
        ε
  trialSubgradient_mem :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      IsSubgradientAt objective (trialPoint k) (subgradient (k + 1))
  subgradient_succ_accepts_of_hasAcceptingBundleSubgradient :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      HasAcceptingBundleSubgradient objective (trialPoint k) (direction k) m₁ →
        SatisfiesConjugateSubgradientAcceptanceTest (subgradient (k + 1)) (direction k) m₁
  iterate_succ_of_accepting :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      HasAcceptingBundleSubgradient objective (trialPoint k) (direction k) m₁ →
        iterate (k + 1) = trialPoint k
  iterate_succ_of_rejecting :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      ¬ HasAcceptingBundleSubgradient objective (trialPoint k) (direction k) m₁ →
        iterate (k + 1) = iterate k
  activeSet_succ :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      activeSet (k + 1) =
        (insert (k + 1) (activeSet k)).filter
          (fun i ↦ ‖iterate i - iterate (k + 1)‖ ≤ ε)

namespace ConjugateSubgradientMethod

def shiftedIterate (method : ConjugateSubgradientMethod n) : ℕ → Point :=
  fun k ↦ method.iterate (k + 1)

def stopsAt (method : ConjugateSubgradientMethod n) (k : ℕ) : Prop :=
  ‖method.direction k‖ ≤ method.η

def SourceStepTwoWeightFeasible
    (method : ConjugateSubgradientMethod n)
    (k : ℕ)
    (lam : ℕ → ℝ) : Prop :=
  Finset.sum (method.activeSet k) lam = 1 ∧
    ∀ i ∈ method.activeSet k, 0 ≤ lam i

def SolvesSourceStepTwoSubproblem
    (method : ConjugateSubgradientMethod n)
    (k : ℕ)
    (lam : ℕ → ℝ) : Prop :=
  SourceStepTwoWeightFeasible method k lam ∧
    (∀ μ : ℕ → ℝ,
      SourceStepTwoWeightFeasible method k μ →
        ‖Finset.sum (method.activeSet k) (fun i ↦ lam i • method.subgradient i)‖ ≤
          ‖Finset.sum (method.activeSet k) (fun i ↦ μ i • method.subgradient i)‖) ∧
    method.direction k =
      -Finset.sum (method.activeSet k) (fun i ↦ lam i • method.subgradient i)

structure Theorem1452Run (n : ℕ) extends ConjugateSubgradientMethod n where
  stepTwoSource (k : ℕ) (_ : 1 ≤ k) :
    ∃ lam : ℕ → ℝ,
      SolvesSourceStepTwoSubproblem toConjugateSubgradientMethod k lam
  stepSize_pos :
    ∀ ⦃k : ℕ⦄,
      1 ≤ k →
      η < ‖direction k‖ →
        0 < stepSize k

variable (m : Theorem1452Run n)
    (hn : ∀ k, 1 ≤ k → ¬ m.stopsAt k)

include hn in
lemma member {k : ℕ} (hk : 1 ≤ k) : k ∈ m.activeSet k := by
  induction k, hk using Nat.le_induction with
  | base => simp [m.activeSet_one]
  | succ k hk _ =>
    rw [m.activeSet_succ _ hk (lt_of_not_ge (hn k hk))]
    simp [m.ε_pos.le]

include hn in
lemma drop {k : ℕ} (hk : 1 ≤ k)
    (ha : HasAcceptingBundleSubgradient m.objective (m.trialPoint k) (m.direction k) m.m₁)
    (hl : m.ε < ‖m.trialPoint k - m.iterate k‖) :
    m.objective (m.iterate (k+1)) + m.m₂ * m.ε * m.η ≤ m.objective (m.iterate k) := by
  have hc : m.η < ‖m.direction k‖ := lt_of_not_ge (hn k hk)
  have hp := m.stepSize_pos hk hc
  obtain ⟨he, ho⟩ := m.trialStep k hk hc
  have hd := ho.resolve_right
    (not_le.mpr ((mul_lt_of_lt_one_left m.ε_pos m.m₃_lt_one).trans hl))
  rw [m.iterate_succ_of_accepting k hk hc ha]
  rw [he, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hl
  have ha' := mul_le_mul_of_nonneg_left
    (mul_le_mul hl.le hc.le m.η_pos.le (mul_nonneg hp.le (norm_nonneg _))) m.m₂_pos.le
  unfold SatisfiesSufficientDescentStep at hd
  linarith

include hn in
lemma nonincrease {k : ℕ} (hk : 1 ≤ k) :
    m.objective (m.iterate (k+1)) ≤ m.objective (m.iterate k) := by
  have hc : m.η < ‖m.direction k‖ := lt_of_not_ge (hn k hk)
  by_cases ha : HasAcceptingBundleSubgradient m.objective (m.trialPoint k) (m.direction k) m.m₁
  · by_cases hl : m.ε < ‖m.trialPoint k - m.iterate k‖
    · have he := drop m hn hk ha hl
      exact le_trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg m.m₂_pos.le m.ε_pos.le) m.η_pos.le)) he
    have ha' := m.iterate_succ_of_accepting k hk hc ha
    have hi : k ∈ (m.activeSet (k+1)).erase (k+1) := by
      rw [Finset.mem_erase, m.activeSet_succ k hk hc, ha', Finset.mem_filter]
      exact ⟨by omega, Finset.mem_insert_of_mem (member m hn hk),
        by rw [norm_sub_rev]; exact not_lt.mp hl⟩
    have hz := (m.stepTwoSpec (k+1) (by omega)).2 k hi
    have hs := (Chapter14.isSubgradientAt_iff _ _ _).mp
      (m.trialSubgradient_mem _ hk hc) (m.iterate k)
    have he : m.iterate k - m.trialPoint k = -(m.stepSize k • m.direction k) := by
      rw [(m.trialStep k hk hc).1]
      abel
    rw [he, inner_neg_right, inner_smul_right, hz, mul_zero, neg_zero, add_zero] at hs
    rw [ha']
    exact hs
  rw [m.iterate_succ_of_rejecting k hk hc ha]

include hn in
/-- The stronger old orthogonality assumption rules out a cofinal
sequence of long accepted steps on every bounded-below run. -/
theorem no_long_tail
    (hb : BddBelow (Set.range (m.objective ∘ m.shiftedIterate)))
    (hl : ∀ N : ℕ, ∃ k ≥ N,
      HasAcceptingBundleSubgradient m.objective (m.trialPoint k) (m.direction k) m.m₁ ∧
      m.ε < ‖m.trialPoint k - m.iterate k‖) : False := by
  obtain ⟨b, hb⟩ := hb
  refine BundleDirections.no_frequent_drop
    (v := fun k => m.objective (m.iterate (k+1)) - b)
    (mul_pos (mul_pos m.m₂_pos m.ε_pos) m.η_pos)
    (fun k => sub_nonneg.mpr (hb ⟨k, rfl⟩))
    (Eventually.of_forall fun k => sub_le_sub (nonincrease m hn (k := k+1) (by omega)) le_rfl) ?_
  rw [frequently_atTop]
  intro N
  obtain ⟨k, hk, ha, hlarge⟩ := hl (N+1)
  refine ⟨k-1, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  linarith only [drop m hn (show 1 ≤ k by omega) ha hlarge]

lemma positiveThresholdFrontierLocalCoreAux
    (method : Theorem1452Run n)
    (q : ℕ)
    (C K δ δshort : ℝ)
    {U : Set (Chapter14.Point n)}
    (h_term :
      Chapter14.HasOpenSublevelTerminationHypotheses
        method.objective
        method.initialPoint
        method.shiftedIterate
        C
        U)
    (hnostop : ∀ j : ℕ, 1 ≤ j → ¬ method.stopsAt j)
    (hlargeTail :
      ∀ N : ℕ,
        ∃ j ≥ N,
          HasAcceptingBundleSubgradient
            method.objective
            (method.trialPoint j)
            (method.direction j)
            method.m₁ ∧
          method.ε < ‖method.trialPoint j - method.iterate j‖)
    (_hK_def :
      let ρ : ℝ := ((1 + 2 * method.m₁) / 3)
      let A : ℝ := method.m₃ * method.ε / method.η
      K = A * ρ / (1 - ρ))
    (_hδ_def : δ = method.m₂ * method.ε * method.η)
    (_hδshort_def : δshort = method.m₂ * method.m₃ * method.ε * method.η)
    (_hK_nonneg : 0 ≤ K)
    (_hδ_pos : 0 < δ)
    (_hδshort_pos : 0 < δshort)
    (_hδshort_le_δ : δshort ≤ δ)
    (_hKC_pos : 0 < K * C ^ 2) :
    (∀ {k : ℕ} {s : ℝ},
      1 ≤ k →
        method.objective (method.iterate k) + K * ‖method.direction k‖ ^ 2 ≤
          method.objective method.initialPoint - s →
        -(K * C ^ 2) ≤ s →
        s < 0 →
        0 ≤ s + (((Nat.succ q : ℕ) : ℝ) * δshort) →
        (¬ ∃ k' ≥ 1,
          method.objective (method.iterate k') ≤
              method.objective method.initialPoint - (K * C ^ 2) ∧
            method.iterate k' ∈ U ∧
            ‖method.direction k'‖ ≤ C) →
        False) ∧
    (∀ {k : ℕ} {t : ℝ},
      1 ≤ k →
        0 ≤ t →
        t < 2 * K * C ^ 2 →
        method.objective (method.iterate k) ≤
          method.objective method.initialPoint - t →
        method.iterate k ∈ U →
        ‖method.direction k‖ ≤ C →
        2 * K * C ^ 2 ≤ t + (((Nat.succ q : ℕ) : ℝ) * δshort) →
        (¬ ∃ k' ≥ 1,
          method.objective (method.iterate k') ≤
              method.objective method.initialPoint - (2 * K * C ^ 2) ∧
            method.iterate k' ∈ U ∧
            ‖method.direction k'‖ ≤ C) →
        False) ∧
    (∀ {r k : ℕ} {t : ℝ},
      1 ≤ k →
        ((r : ℝ) * (K * C ^ 2)) ≤ t →
        0 ≤ t →
        t < (((Nat.succ (Nat.succ r) : ℕ) : ℝ) * (K * C ^ 2)) →
        method.objective (method.iterate k) ≤
          method.objective method.initialPoint - (t + K * C ^ 2) →
        method.iterate k ∈ U →
        ‖method.direction k‖ ≤ C →
        (((Nat.succ (Nat.succ r) : ℕ) : ℝ) * (K * C ^ 2)) ≤
          t + (((Nat.succ q : ℕ) : ℝ) * δshort) →
        (¬ ∃ k' ≥ 1,
          method.objective (method.iterate k') ≤
              method.objective method.initialPoint -
                (((Nat.succ (Nat.succ (Nat.succ r)) : ℕ) : ℝ) * (K * C ^ 2)) ∧
            method.iterate k' ∈ U ∧
            ‖method.direction k'‖ ≤ C) →
        False) ∧
    (∀ {k : ℕ} {t : ℝ},
      1 ≤ k →
        0 ≤ t →
        t < K * C ^ 2 →
        method.objective (method.iterate k) ≤
          method.objective method.initialPoint - t →
        method.iterate k ∈ U →
        ‖method.direction k‖ ≤ C →
        0 ≤ t + (((Nat.succ q : ℕ) : ℝ) * δshort) →
        (¬ ∃ k' ≥ 1,
          method.objective (method.iterate k') ≤
              method.objective method.initialPoint - (K * C ^ 2) ∧
            method.iterate k' ∈ U ∧
            ‖method.direction k'‖ ≤ C) →
        False) := by
  exact (no_long_tail method hnostop h_term.2.2.2.2 hlargeTail).elim

end ConjugateSubgradientMethod
end SunYuan.OriginalConjugate
