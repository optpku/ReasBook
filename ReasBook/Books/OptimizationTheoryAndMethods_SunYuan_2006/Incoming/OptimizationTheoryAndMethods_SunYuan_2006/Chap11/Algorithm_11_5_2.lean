/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.EqualityConstrained.QuarteringSearch

open Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Algorithm_11_5_2.lean
The acceptance predicate represents condition (11.5.13) on the parameter `μ`,
the stage, the trial step, and the point on the stagewise trial path.
-/
#check (_root_.LinearlyConstrainedQuarteringSearchMethod : ℕ → ℕ → Type)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.mk :
  ∀ {ambientDim constraintDim : ℕ}
    (constraintMatrix : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (constraintTarget : EuclideanSpace ℝ (Fin constraintDim))
    (μ γ : ℝ)
    (initialPoint : EuclideanSpace ℝ (Fin ambientDim))
    (trialPoint : ℕ → ℝ → EuclideanSpace ℝ (Fin ambientDim))
    (accepts : ℝ → ℕ → ℝ → EuclideanSpace ℝ (Fin ambientDim) → Prop)
    (iterate : ℕ → EuclideanSpace ℝ (Fin ambientDim))
    (stepSize : ℕ → ℝ) (quarteringCount : ℕ → ℕ),
    μ ∈ Set.Ioo (0 : ℝ) 1 →
    0 < γ →
    initialPoint ∈ linearlyConstrainedFeasibleSet constraintMatrix constraintTarget →
    iterate 1 = initialPoint →
    (∀ k, 1 ≤ k → trialPoint k 0 = iterate k) →
    stepSize 0 = 1 →
    (∀ k, 1 ≤ k →
      IsLinearlyConstrainedQuarteringAcceptedStep
        (fun α ↦ accepts μ k α (trialPoint k α))
        γ (stepSize (k - 1)) (stepSize k) (quarteringCount k)) →
    (∀ k, 1 ≤ k → iterate (k + 1) = trialPoint k (stepSize k)) →
    LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)

#check (@_root_.linearlyConstrainedFeasibleSet :
  ∀ {ambientDim constraintDim : ℕ}
    (A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (b : EuclideanSpace ℝ (Fin constraintDim)),
    Set (EuclideanSpace ℝ (Fin ambientDim)))

#check (@_root_.mem_linearlyConstrainedFeasibleSet_iff :
  ∀ {ambientDim constraintDim : ℕ}
    (A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (b : EuclideanSpace ℝ (Fin constraintDim)) (x : EuclideanSpace ℝ (Fin ambientDim)),
    x ∈ linearlyConstrainedFeasibleSet A b ↔ Aᵀ *ᵥ WithLp.ofLp x = WithLp.ofLp b)

#check (_root_.linearlyConstrainedQuarteringTrialSeed :
  ∀ (γ αPrev : ℝ),
    ℝ)

#check (_root_.linearlyConstrainedQuarteringTrialSeed_eq :
  ∀ (γ αPrev : ℝ),
    linearlyConstrainedQuarteringTrialSeed γ αPrev = max (2 * αPrev) γ)

#check (_root_.linearlyConstrainedQuarteringTrialStep :
  ∀ (γ αPrev : ℝ) (m : ℕ),
    ℝ)

#check (_root_.linearlyConstrainedQuarteringTrialStep_eq :
  ∀ (γ αPrev : ℝ) (m : ℕ),
    linearlyConstrainedQuarteringTrialStep γ αPrev m =
      linearlyConstrainedQuarteringTrialSeed γ αPrev / (4 : ℝ) ^ m)

#check (_root_.IsLinearlyConstrainedQuarteringAcceptedStep :
  ∀ (accepts : ℝ → Prop) (γ αPrev α : ℝ) (m : ℕ),
    Prop)

#check (_root_.isLinearlyConstrainedQuarteringAcceptedStep_iff :
  ∀ (accepts : ℝ → Prop) (γ αPrev α : ℝ) (m : ℕ),
    IsLinearlyConstrainedQuarteringAcceptedStep accepts γ αPrev α m ↔
      α = linearlyConstrainedQuarteringTrialStep γ αPrev m ∧
        accepts α ∧
        ∀ j : ℕ, j < m → ¬ accepts (linearlyConstrainedQuarteringTrialStep γ αPrev j))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.iterateAt :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) (k : ℕ),
    EuclideanSpace ℝ (Fin ambientDim))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.iterateAt_eq :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) (k : ℕ),
    method.iterateAt k = method.iterate k)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.acceptsAt :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin ambientDim)),
    Prop)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.acceptsAt_iff :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin ambientDim)),
    method.acceptsAt k α x ↔ method.accepts method.μ k α x)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.acceptedAt :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ),
    Prop)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.acceptedAt_iff_acceptsAt :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ),
    method.acceptedAt k α ↔ method.acceptsAt k α (method.trialPoint k α))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.acceptedAt_iff :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ) (α : ℝ),
    method.acceptedAt k α ↔
      method.accepts method.μ k α (method.trialPoint k α))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.trialSeedAt :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ),
    ℝ)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.trialSeedAt_eq :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k : ℕ),
    method.trialSeedAt k =
      linearlyConstrainedQuarteringTrialSeed method.γ (method.stepSize (k - 1)))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.trialStepAt :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k j : ℕ),
    ℝ)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.trialStepAt_eq :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (k j : ℕ),
    method.trialStepAt k j =
      linearlyConstrainedQuarteringTrialStep method.γ (method.stepSize (k - 1)) j)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.feasibleSet :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim),
    Set (EuclideanSpace ℝ (Fin ambientDim)))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.feasibleSet_eq :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim),
    method.feasibleSet =
      linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.mem_feasibleSet_iff :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    (x : EuclideanSpace ℝ (Fin ambientDim)),
    x ∈ method.feasibleSet ↔
      method.constraintMatrixᵀ *ᵥ WithLp.ofLp x = WithLp.ofLp method.constraintTarget)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.initialPoint_mem_feasibleSet :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim),
    method.initialPoint ∈ method.feasibleSet)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.iterate_one_eq_initialPoint :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim),
    method.iterate 1 = method.initialPoint)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.trialPoint_zero_eq_iterate :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k),
    method.trialPoint k 0 = method.iterate k)

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.acceptedStep_spec :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k),
    IsLinearlyConstrainedQuarteringAcceptedStep
      (method.acceptedAt k)
      method.γ
      (method.stepSize (k - 1))
      (method.stepSize k)
      (method.quarteringCount k))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.stepSize_eq_trialStep :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k),
    method.stepSize k = method.trialStepAt k (method.quarteringCount k))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.stepSize_accepted :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k),
    method.acceptedAt k (method.stepSize k))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.minimal_quarteringCount :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) {k j : ℕ}
    (hk : 1 ≤ k) (hj : j < method.quarteringCount k),
    ¬ method.acceptedAt k (method.trialStepAt k j))

#check (@_root_.LinearlyConstrainedQuarteringSearchMethod.iterate_succ_eq_trialPoint :
  ∀ {ambientDim constraintDim : ℕ}
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
    {k : ℕ} (hk : 1 ≤ k),
    method.iterate (k + 1) = method.trialPoint k (method.stepSize k))
