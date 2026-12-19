/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Optimization.LineSearch.PolyhedralDirection

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Exercise_11_1.lean
The primal search minimizes the linear pairing `dᵀ ∇ f(x)` on the unit ball subject
to inward inequalities at the active constraints of `Aᵀ x ≥ b`. Its feasible set
and objective give a convex program, and strict negativity at a feasible base
point certifies feasible descent. The dual maximization uses nonnegative
multipliers supported on the active constraints and objective
`λ ↦ -‖∇ f(x) - A λ‖`.
-/
#check (_root_.PolyhedralDirection.convexOn_objective :
    ∀ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    ConvexOn ℝ (_root_.PolyhedralDirection.feasibleSet A b x)
      (_root_.PolyhedralDirection.objective f x))

#check (_root_.linearlyConstrainedPolyhedron :
    ∀ {n m : ℕ},
    Matrix (Fin n) (Fin m) ℝ →
    EuclideanSpace ℝ (Fin m) →
    Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.mem_linearlyConstrainedPolyhedron_iff :
    ∀ {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    x ∈ linearlyConstrainedPolyhedron A b ↔ ∀ i : Fin m, b i ≤ (A.transpose.mulVec x.ofLp) i)

#check (_root_.PolyhedralDirection.activeConstraints :
    ∀ {n m : ℕ},
    Matrix (Fin n) (Fin m) ℝ →
    EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n) →
    Set (Fin m))

#check (_root_.PolyhedralDirection.mem_activeConstraints_iff :
    ∀ {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m),
    i ∈ _root_.PolyhedralDirection.activeConstraints A b x ↔ (A.transpose.mulVec x.ofLp) i = b i)

#check (_root_.PolyhedralDirection.feasibleSet :
    ∀ {n m : ℕ},
    Matrix (Fin n) (Fin m) ℝ →
    EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n) →
    Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.PolyhedralDirection.mem_feasibleSet_iff :
    ∀ {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)),
    d ∈ _root_.PolyhedralDirection.feasibleSet A b x ↔
      ‖d‖ ≤ 1 ∧
        ∀ i ∈ _root_.PolyhedralDirection.activeConstraints A b x, 0 ≤ (A.transpose.mulVec d.ofLp) i)

#check (_root_.PolyhedralDirection.convex_feasibleSet :
    ∀ {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    Convex ℝ (_root_.PolyhedralDirection.feasibleSet A b x))

#check (_root_.PolyhedralDirection.exists_smallStep :
    ∀ {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    {x d : EuclideanSpace ℝ (Fin n)},
    x ∈ linearlyConstrainedPolyhedron A b →
    d ∈ _root_.PolyhedralDirection.feasibleSet A b x →
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, x + t • d ∈ linearlyConstrainedPolyhedron A b)

#check (_root_.PolyhedralDirection.objective :
    ∀ {n : ℕ},
    (EuclideanSpace ℝ (Fin n) → ℝ) →
    EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → ℝ)

#check (_root_.PolyhedralDirection.objective_apply :
    ∀ {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)),
    _root_.PolyhedralDirection.objective f x d = inner ℝ d (gradient f x))

#check (_root_.PolyhedralDirection.isFeasibleGradientDescent_of_objective_neg :
    ∀ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    {x d : EuclideanSpace ℝ (Fin n)},
    x ∈ linearlyConstrainedPolyhedron A b →
    d ∈ _root_.PolyhedralDirection.feasibleSet A b x →
    _root_.PolyhedralDirection.objective f x d < 0 →
    LineSearch.IsFeasibleGradientDescent f x (linearlyConstrainedPolyhedron A b) d)

#check (_root_.PolyhedralDirection.dualFeasibleSet :
    ∀ {n m : ℕ},
    Matrix (Fin n) (Fin m) ℝ →
    EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n) →
    Set (EuclideanSpace ℝ (Fin m)))

#check (_root_.PolyhedralDirection.mem_dualFeasibleSet_iff :
    ∀ {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)),
    lam ∈ _root_.PolyhedralDirection.dualFeasibleSet A b x ↔
      (∀ i ∈ _root_.PolyhedralDirection.activeConstraints A b x, 0 ≤ lam i) ∧
        ∀ i ∉ _root_.PolyhedralDirection.activeConstraints A b x, lam i = 0)

#check (_root_.PolyhedralDirection.dualObjective :
    ∀ {n m : ℕ},
    (EuclideanSpace ℝ (Fin n) → ℝ) → Matrix (Fin n) (Fin m) ℝ →
    EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ)

#check (_root_.PolyhedralDirection.dualObjective_apply :
    ∀ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)),
    _root_.PolyhedralDirection.dualObjective f A x lam =
      -‖gradient f x - WithLp.toLp 2 (A.mulVec lam.ofLp)‖)
