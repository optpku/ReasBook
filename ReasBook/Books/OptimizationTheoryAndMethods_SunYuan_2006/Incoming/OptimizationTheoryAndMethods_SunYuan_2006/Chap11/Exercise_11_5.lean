/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.GradientDescent.Box

variable {n : ℕ}

#check (_root_.EuclideanSpace.closedBox :
  EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.EuclideanSpace.mem_closedBox_iff :
  ∀ (lower upper x : EuclideanSpace ℝ (Fin n)),
    x ∈ EuclideanSpace.closedBox lower upper ↔ ∀ i, lower i ≤ x i ∧ x i ≤ upper i)

#check (_root_.EuclideanSpace.projectBox :
  ∀ (lower upper : EuclideanSpace ℝ (Fin n)),
    (∀ i, lower i ≤ upper i) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

#check (_root_.EuclideanSpace.projectBox_apply :
  ∀ (lower upper : EuclideanSpace ℝ (Fin n)) (h_bounds : ∀ i, lower i ≤ upper i)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    EuclideanSpace.projectBox lower upper h_bounds x i = max (lower i) (min (upper i) (x i)))

#check (_root_.EuclideanSpace.projectBox_mem_closedBox :
  ∀ (lower upper : EuclideanSpace ℝ (Fin n)) (h_bounds : ∀ i, lower i ≤ upper i)
    (x : EuclideanSpace ℝ (Fin n)),
    EuclideanSpace.projectBox lower upper h_bounds x ∈ EuclideanSpace.closedBox lower upper)

#check (_root_.GradientProjection.boxStep :
  (EuclideanSpace ℝ (Fin n) → ℝ) → ∀ (lowerBound upperBound : EuclideanSpace ℝ (Fin n)),
    (∀ i, lowerBound i ≤ upperBound i) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

#check (_root_.GradientProjection.boxStep_eq :
  ∀ (objective : EuclideanSpace ℝ (Fin n) → ℝ) (lowerBound upperBound : EuclideanSpace ℝ (Fin n))
    (h_bounds : ∀ i, lowerBound i ≤ upperBound i) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)),
    GradientProjection.boxStep objective lowerBound upperBound h_bounds α x =
      EuclideanSpace.projectBox lowerBound upperBound h_bounds (x - α • gradient objective x))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Exercise_11_5.lean
The projected-gradient algorithm for minimizing `objective x` subject to
`lowerBound i ≤ x i ≤ upperBound i` for every coordinate starts at `x₁ = initialPoint`.
For `k ≥ 1`, subtract `stepSize k • gradient objective xₖ` from `xₖ` and project onto the box
by applying `Set.projIcc` in each coordinate. The sequence also uses `initialPoint` at index zero.
-/
#check (_root_.GradientProjection.boxIterates :
  (EuclideanSpace ℝ (Fin n) → ℝ) → ∀ (lowerBound upperBound : EuclideanSpace ℝ (Fin n)),
    (∀ i, lowerBound i ≤ upperBound i) → EuclideanSpace ℝ (Fin n) →
      (ℕ → ℝ) → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.GradientProjection.boxIterates_one :
  ∀ (objective : EuclideanSpace ℝ (Fin n) → ℝ) (lowerBound upperBound : EuclideanSpace ℝ (Fin n))
    (h_bounds : ∀ i, lowerBound i ≤ upperBound i)
    (initialPoint : EuclideanSpace ℝ (Fin n)) (stepSize : ℕ → ℝ),
    GradientProjection.boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize 1 =
      initialPoint)

#check (_root_.GradientProjection.boxIterates_one_mem_closedBox :
  ∀ (objective : EuclideanSpace ℝ (Fin n) → ℝ) (lowerBound upperBound : EuclideanSpace ℝ (Fin n))
    (h_bounds : ∀ i, lowerBound i ≤ upperBound i)
    (initialPoint : EuclideanSpace ℝ (Fin n)) (stepSize : ℕ → ℝ),
    initialPoint ∈ EuclideanSpace.closedBox lowerBound upperBound →
      GradientProjection.boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize 1 ∈
        EuclideanSpace.closedBox lowerBound upperBound)

#check (_root_.GradientProjection.boxIterates_succ :
  ∀ (objective : EuclideanSpace ℝ (Fin n) → ℝ) (lowerBound upperBound : EuclideanSpace ℝ (Fin n))
    (h_bounds : ∀ i, lowerBound i ≤ upperBound i)
    (initialPoint : EuclideanSpace ℝ (Fin n)) (stepSize : ℕ → ℝ) (k : ℕ),
    1 ≤ k →
      GradientProjection.boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize (k + 1) =
        GradientProjection.boxStep objective lowerBound upperBound h_bounds (stepSize k)
          (GradientProjection.boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize k))

#check (_root_.GradientProjection.boxIterates_succ_eq_projectBox :
  ∀ (objective : EuclideanSpace ℝ (Fin n) → ℝ) (lowerBound upperBound : EuclideanSpace ℝ (Fin n))
    (h_bounds : ∀ i, lowerBound i ≤ upperBound i)
    (initialPoint : EuclideanSpace ℝ (Fin n)) (stepSize : ℕ → ℝ) (k : ℕ),
    1 ≤ k →
      GradientProjection.boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize (k + 1) =
        EuclideanSpace.projectBox lowerBound upperBound h_bounds
          (GradientProjection.boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize k -
            stepSize k • gradient objective
              (GradientProjection.boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize k)))

#check (_root_.GradientProjection.boxIterates_mem_closedBox :
  ∀ (objective : EuclideanSpace ℝ (Fin n) → ℝ) (lowerBound upperBound : EuclideanSpace ℝ (Fin n))
    (h_bounds : ∀ i, lowerBound i ≤ upperBound i)
    (initialPoint : EuclideanSpace ℝ (Fin n)) (stepSize : ℕ → ℝ),
    initialPoint ∈ EuclideanSpace.closedBox lowerBound upperBound →
      ∀ (k : ℕ), 1 ≤ k →
        GradientProjection.boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize k ∈
          EuclideanSpace.closedBox lowerBound upperBound)
