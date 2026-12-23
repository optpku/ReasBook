/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_5_3

noncomputable section

open Chapter14

namespace TwoToleranceBundleMethod

variable {n : ℕ}
/-- Helper for Chapter14 Theorem 14.5.4: the initial bundle cut already gives a global affine
minorant at the initial iterate, and the recorded slack `t_1^(1) = 1` only weakens that
supporting inequality. -/
lemma initialCut_support
    (method : TwoToleranceBundleMethod n)
    (x : Chapter14.Point n) :
    method.objective (method.iterate 1) -
        method.linearizationError 1 (0 : Fin 1) +
          inner ℝ (method.subgradient 1) (x - method.iterate 1) ≤
      method.objective x := by
  -- Start from the true subgradient inequality at the initial point and then weaken it by the
  -- recorded unit slack `t_1^(1) = 1`.
  have hsub :
      method.objective (method.iterate 1) +
          inner ℝ (method.subgradient 1) (x - method.iterate 1) ≤
        method.objective x := by
    have hsub0 :=
      (Chapter14.isSubgradientAt_iff
        method.objective
        method.initialPoint
        (method.subgradient 1)).1 method.subgradient_one_mem_at_initialPoint x
    simpa [method.iterate_one] using hsub0
  have hweaken :
      method.objective (method.iterate 1) -
          method.linearizationError 1 (0 : Fin 1) +
            inner ℝ (method.subgradient 1) (x - method.iterate 1) ≤
        method.objective (method.iterate 1) +
          inner ℝ (method.subgradient 1) (x - method.iterate 1) := by
    rw [method.linearizationError_one]
    nlinarith
  exact le_trans hweaken hsub

/-- Helper for Chapter14 Theorem 14.5.4: a serious Step-4 update transports every previously
valid bundle cut to the corresponding old cut at the next stage. -/
lemma seriousOldCut_support_transfer
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖)
    (hserious :
      SatisfiesSufficientDescentStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.direction k)
        (method.trialStepSize k)
        method.m2)
    {i : Fin k}
    {x : Chapter14.Point n}
    (hsupport :
      method.objective (method.iterate k) -
          method.linearizationError k i +
            inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate k) ≤
        method.objective x) :
    method.objective (method.iterate (k + 1)) -
        method.linearizationError (k + 1) (Fin.castSucc i) +
          inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate (k + 1)) ≤
      method.objective x := by
  -- Rewrite the serious successor formulas until the new-stage affine minorant literally
  -- becomes the old one.
  have hnext := method.iterate_succ_eq_trialPoint_of_serious hk hcont hserious
  have htrial := method.trialPoint_eq_add_smul_direction hk hcont
  rw [method.linearizationError_succ_of_serious_old k hk hcont hserious i]
  rw [hnext, htrial]
  simpa [sub_eq_add_neg, inner_sub_right, inner_add_right, inner_smul_right,
    add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using hsupport

/-- Helper for Chapter14 Theorem 14.5.4: on a serious stage, the newly inserted cut is an affine
minorant at the new iterate; the recorded slack `1` only weakens that exact support. -/
lemma seriousNewCut_support
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖)
    (hserious :
      SatisfiesSufficientDescentStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.direction k)
        (method.trialStepSize k)
        method.m2)
    (x : Chapter14.Point n) :
    method.objective (method.iterate (k + 1)) -
        method.linearizationError (k + 1) (Fin.last k) +
          inner ℝ (method.subgradient (k + 1)) (x - method.iterate (k + 1)) ≤
      method.objective x := by
  -- The new trial subgradient lives at the serious successor iterate itself, so only the
  -- recorded unit slack must be discarded.
  have hsub0 :=
    (Chapter14.isSubgradientAt_iff
      method.objective
      (method.trialPoint k)
      (method.subgradient (k + 1))).1
      (method.trialSubgradient_memAt hk hcont) x
  have hsub :
      method.objective (method.iterate (k + 1)) +
          inner ℝ (method.subgradient (k + 1)) (x - method.iterate (k + 1)) ≤
        method.objective x := by
    simpa [method.iterate_succ_eq_trialPoint_of_serious hk hcont hserious] using hsub0
  have hweaken :
      method.objective (method.iterate (k + 1)) -
          method.linearizationError (k + 1) (Fin.last k) +
            inner ℝ (method.subgradient (k + 1)) (x - method.iterate (k + 1)) ≤
        method.objective (method.iterate (k + 1)) +
          inner ℝ (method.subgradient (k + 1)) (x - method.iterate (k + 1)) := by
    rw [method.linearizationError_succ_of_serious_new k hk hcont hserious]
    nlinarith
  exact le_trans hweaken hsub

/-- Helper for Chapter14 Theorem 14.5.4: a null Step-5 update leaves every previous bundle cut
unchanged because the iterate and the stored old errors stay fixed. -/
lemma nullOldCut_support_transfer
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖)
    (hnull :
      ¬ SatisfiesSufficientDescentStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.direction k)
        (method.trialStepSize k)
        method.m2)
    {i : Fin k}
    {x : Chapter14.Point n}
    (hsupport :
      method.objective (method.iterate k) -
          method.linearizationError k i +
            inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate k) ≤
        method.objective x) :
    method.objective (method.iterate (k + 1)) -
        method.linearizationError (k + 1) (Fin.castSucc i) +
          inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate (k + 1)) ≤
      method.objective x := by
  -- On a null step the iterate does not move and the old bundle errors are copied verbatim.
  rw [method.iterate_succ_eq_self_of_null hk hcont hnull,
    method.linearizationError_succ_of_null_old k hk hcont hnull]
  simpa using hsupport

/-- Helper for Chapter14 Theorem 14.5.4: on a null stage, the newly inserted cut is exactly the
trial-point affine minorant rewritten at the unchanged iterate. -/
lemma nullNewCut_support
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖)
    (hnull :
      ¬ SatisfiesSufficientDescentStep
        method.objective
        (method.iterate k)
        (method.trialPoint k)
        (method.direction k)
        (method.trialStepSize k)
        method.m2)
    (x : Chapter14.Point n) :
    method.objective (method.iterate (k + 1)) -
        method.linearizationError (k + 1) (Fin.last k) +
          inner ℝ (method.subgradient (k + 1)) (x - method.iterate (k + 1)) ≤
      method.objective x := by
  -- Rewrite the trial-point subgradient inequality through the null-step update and the exact
  -- new-cut linearization error formula.
  have hsub0 :=
    (Chapter14.isSubgradientAt_iff
      method.objective
      (method.trialPoint k)
      (method.subgradient (k + 1))).1
      (method.trialSubgradient_memAt hk hcont) x
  have hsub :
      method.objective (method.trialPoint k) +
          inner ℝ (method.subgradient (k + 1)) (x - method.trialPoint k) ≤
        method.objective x := by
    simpa using hsub0
  have hrewrite :
      method.objective (method.iterate (k + 1)) -
          method.linearizationError (k + 1) (Fin.last k) +
            inner ℝ (method.subgradient (k + 1)) (x - method.iterate (k + 1)) =
        method.objective (method.trialPoint k) +
          inner ℝ (method.subgradient (k + 1)) (x - method.trialPoint k) := by
    rw [method.iterate_succ_eq_self_of_null hk hcont hnull,
      method.linearizationError_succ_of_null_new k hk hcont hnull,
      method.trialPoint_eq_add_smul_direction hk hcont]
    have hinner :
        inner ℝ (method.subgradient (k + 1)) (x - method.iterate k) -
            method.trialStepSize k *
              inner ℝ (method.subgradient (k + 1)) (method.direction k) =
          inner ℝ (method.subgradient (k + 1))
            (x - method.iterate k - method.trialStepSize k • method.direction k) := by
      rw [← inner_smul_right, ← inner_sub_right]
    calc
      method.objective (method.iterate k) -
          (method.objective (method.iterate k) -
              method.objective (method.iterate k + method.trialStepSize k • method.direction k) +
            method.trialStepSize k *
              inner ℝ (method.subgradient (k + 1)) (method.direction k)) +
        inner ℝ (method.subgradient (k + 1)) (x - method.iterate k)
          =
        method.objective (method.iterate k + method.trialStepSize k • method.direction k) +
          (inner ℝ (method.subgradient (k + 1)) (x - method.iterate k) -
            method.trialStepSize k *
              inner ℝ (method.subgradient (k + 1)) (method.direction k)) := by
              ring
      _ =
        method.objective (method.iterate k + method.trialStepSize k • method.direction k) +
          inner ℝ (method.subgradient (k + 1))
            (x - method.iterate k - method.trialStepSize k • method.direction k) := by
              rw [hinner]
      _ =
        method.objective (method.iterate k + method.trialStepSize k • method.direction k) +
          inner ℝ (method.subgradient (k + 1))
            (x - (method.iterate k + method.trialStepSize k • method.direction k)) := by
              congr 1
              simp [sub_eq_add_neg, add_assoc, add_comm]
  rw [hrewrite]
  exact hsub


/-- Helper for Chapter14 Theorem 14.5.4: before the first stopping stage, every stored bundle
cut yields a global affine minorant at the current iterate with slack given by the recorded
`linearizationError`. -/
lemma linearizationError_support_before_stop
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnostop :
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ method.stopsAt j)
    (i : Fin k)
    (x : Chapter14.Point n) :
    method.objective (method.iterate k) -
        method.linearizationError k i +
          inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate k) ≤
      method.objective x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero =>
          cases hk
      | succ k =>
          cases k with
          | zero =>
              -- At stage `1`, the unique cut is the initial subgradient cut.
              cases i using Fin.cases with
              | zero =>
                  simpa using initialCut_support method x
              | succ i =>
                  cases i with
                  | mk val isLt =>
                      cases isLt
          | succ j =>
              have hkPrev : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
              have hnostopPrev :
                  ∀ l : ℕ, 1 ≤ l → l < j + 1 → ¬ method.stopsAt l := by
                intro l hl hlt
                exact hnostop l hl (by omega)
              have hcont : method.eta < ‖method.direction (j + 1)‖ := by
                have hnotstop : ¬ method.stopsAt (j + 1) :=
                  hnostop (j + 1) hkPrev (Nat.lt_succ_self (j + 1))
                rw [method.stopsAt_iff] at hnotstop
                exact lt_of_not_ge hnotstop
              by_cases hserious :
                  SatisfiesSufficientDescentStep
                    method.objective
                    (method.iterate (j + 1))
                    (method.trialPoint (j + 1))
                    (method.direction (j + 1))
                    (method.trialStepSize (j + 1))
                    method.m2
              · -- On a serious step, old cuts transport and the new trial cut is directly valid.
                rcases Fin.eq_castSucc_or_eq_last i with ⟨iPrev, rfl⟩ | rfl
                · have hprev :
                      method.objective (method.iterate (j + 1)) -
                          method.linearizationError (j + 1) iPrev +
                            inner ℝ (method.subgradient (iPrev.1 + 1))
                              (x - method.iterate (j + 1)) ≤
                        method.objective x :=
                    ih (j + 1) (by omega) hkPrev hnostopPrev iPrev
                  exact
                    seriousOldCut_support_transfer
                      method
                      hkPrev
                      hcont
                      hserious
                      hprev
                · exact seriousNewCut_support method hkPrev hcont hserious x
              · -- On a null step, old cuts are copied and the new cut is the exact null-step
                -- affine minorant rewritten at the unchanged iterate.
                rcases Fin.eq_castSucc_or_eq_last i with ⟨iPrev, rfl⟩ | rfl
                · have hprev :
                      method.objective (method.iterate (j + 1)) -
                          method.linearizationError (j + 1) iPrev +
                            inner ℝ (method.subgradient (iPrev.1 + 1))
                              (x - method.iterate (j + 1)) ≤
                        method.objective x :=
                    ih (j + 1) (by omega) hkPrev hnostopPrev iPrev
                  exact
                    nullOldCut_support_transfer
                      method
                      hkPrev
                      hcont
                      hserious
                      hprev
                · exact nullNewCut_support method hkPrev hcont hserious x

/-- Helper for Chapter14 Theorem 14.5.4: the bundle cut with index `j + 1` is supported at the
base point where its subgradient was recorded, namely `x₁` for the initial cut and `y_j` for
later cuts. -/
def bundleCutBasePoint
    (method : TwoToleranceBundleMethod n) :
    ℕ → Chapter14.Point n
  | 0 => method.initialPoint
  | j + 1 => method.trialPoint (j + 1)

/-- Helper for Chapter14 Theorem 14.5.4: the normalized bundle gap of the `i`-th stored cut at
stage `k` is its exact affine-model gap at the current iterate `x_k`. -/
def bundleCutGapAt
    (method : TwoToleranceBundleMethod n) :
    (k : ℕ) → Fin k → ℝ :=
  fun k i ↦
    method.objective (method.iterate k) -
      method.objective (bundleCutBasePoint method i.1) +
        inner ℝ (method.subgradient (i.1 + 1))
          (bundleCutBasePoint method i.1 - method.iterate k)

/-- Helper for Chapter14 Theorem 14.5.4: before the first stopping stage, each stored bundle
subgradient is still attached to its original supporting point. -/
lemma subgradient_mem_at_bundleCutBasePoint_before_stop
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (_ : 1 ≤ k)
    (hnostop :
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ method.stopsAt j)
    (i : Fin k) :
    IsSubgradientAt
      method.objective
      (bundleCutBasePoint method i.1)
      (method.subgradient (i.1 + 1)) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero =>
      -- The initial cut keeps the original initial-point subgradient.
      simpa [bundleCutBasePoint] using method.subgradient_one_mem_at_initialPoint
  | succ i =>
      -- Every later cut was created at an earlier continuing-stage trial point.
      have hi_one : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
      have hi_lt : i + 1 < k := hi
      have hnotstop : ¬ method.stopsAt (i + 1) :=
        hnostop (i + 1) hi_one hi_lt
      have hcont : method.eta < ‖method.direction (i + 1)‖ := by
        have hstop : ¬ ‖method.direction (i + 1)‖ ≤ method.eta := by
          simpa [method.stopsAt_iff] using hnotstop
        exact lt_of_not_ge hstop
      simpa [bundleCutBasePoint] using method.trialSubgradient_memAt hi_one hcont

/-- Helper for Chapter14 Theorem 14.5.4: the normalized gap rewrites the supporting affine cut
at stage `k` without any extra recorded slack. -/
lemma bundleCut_support_before_stop
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnostop :
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ method.stopsAt j)
    (i : Fin k)
    (x : Chapter14.Point n) :
    method.objective (method.iterate k) -
        bundleCutGapAt method k i +
          inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate k) ≤
      method.objective x := by
  -- Re-express the normalized cut through its original support point and apply the exact
  -- subgradient inequality there.
  have hsub :=
    (Chapter14.isSubgradientAt_iff
      method.objective
      (bundleCutBasePoint method i.1)
      (method.subgradient (i.1 + 1))).1
      (subgradient_mem_at_bundleCutBasePoint_before_stop method hk hnostop i)
      x
  have hinner :
      inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate k) -
          inner ℝ (method.subgradient (i.1 + 1))
            (bundleCutBasePoint method i.1 - method.iterate k) =
        inner ℝ (method.subgradient (i.1 + 1))
          (x - bundleCutBasePoint method i.1) := by
    rw [← inner_sub_right]
    congr 1
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  calc
    method.objective (method.iterate k) -
        bundleCutGapAt method k i +
          inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate k)
        =
      method.objective (bundleCutBasePoint method i.1) +
        (inner ℝ (method.subgradient (i.1 + 1)) (x - method.iterate k) -
          inner ℝ (method.subgradient (i.1 + 1))
            (bundleCutBasePoint method i.1 - method.iterate k)) := by
          simp [bundleCutGapAt, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ =
      method.objective (bundleCutBasePoint method i.1) +
        inner ℝ (method.subgradient (i.1 + 1))
          (x - bundleCutBasePoint method i.1) := by
            rw [hinner]
    _ ≤ method.objective x := hsub

/-- Helper for Chapter14 Theorem 14.5.4: the exact normalized bundle gap is always
nonnegative before the first stopping stage because it is the model error at `x_k`. -/
lemma bundleCutGapAt_nonneg_before_stop
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnostop :
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ method.stopsAt j)
    (i : Fin k) :
    0 ≤ bundleCutGapAt method k i := by
  -- Evaluate the exact support inequality at the current iterate `x_k`.
  have hsupp :=
    bundleCut_support_before_stop method hk hnostop i (method.iterate k)
  simpa [bundleCutGapAt] using hsupp

/-- Helper for Chapter14 Theorem 14.5.4: the exact normalized bundle gap never exceeds the
recorded `linearizationError`, so the raw transport layer still bounds the corrected model. -/
lemma bundleCutGapAt_le_linearizationError_before_stop
    (method : TwoToleranceBundleMethod n)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnostop :
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ method.stopsAt j)
    (i : Fin k) :
    bundleCutGapAt method k i ≤ method.linearizationError k i := by
  -- Compare the raw transported support inequality against the supporting point of the same
  -- stored cut.
  have hsupport :=
    linearizationError_support_before_stop
      method
      hk
      hnostop
      i
      (bundleCutBasePoint method i.1)
  dsimp [bundleCutGapAt] at *
  linarith


end TwoToleranceBundleMethod
