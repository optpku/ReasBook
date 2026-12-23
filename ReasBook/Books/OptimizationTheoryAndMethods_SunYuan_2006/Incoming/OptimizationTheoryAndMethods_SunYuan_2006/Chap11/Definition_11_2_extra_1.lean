/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.EqualityConstrained.ReducedGradient

#check (_root_.partialGradientB :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (_ : EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN)),
    EuclideanSpace ℝ (Fin nB))

#check (_root_.EqualityConstrained.partialGradientB_eq :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.partialGradientB f xB xN = gradient (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN) xB)

#check (_root_.partialGradientN :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (_ : EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN)),
    EuclideanSpace ℝ (Fin nN))

#check (_root_.EqualityConstrained.partialGradientN_eq :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.partialGradientN f xB xN = gradient (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN) xN)

#check (_root_.EqualityConstrained.basicVariableJacobian :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (_ : EuclideanSpace ℝ (Fin nN)),
    Matrix (Fin nB) (Fin nN) ℝ)

#check (_root_.EqualityConstrained.basicVariableJacobian_eq :
  ∀ {nB nN : ℕ}
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.EqualityConstrained.basicVariableJacobian xBMap xN =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
        (fderiv ℝ xBMap xN).toLinearMap)

#check (_root_.constraintJacobianB :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN)),
    Matrix (Fin nB) (Fin nB) ℝ)

#check (_root_.EqualityConstrained.constraintJacobianB_eq :
  ∀ {nB nN : ℕ}
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.constraintJacobianB c xB xN =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
        (fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB).toLinearMap)

#check (_root_.constraintJacobianN :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN)),
    Matrix (Fin nB) (Fin nN) ℝ)

#check (_root_.EqualityConstrained.constraintJacobianN_eq :
  ∀ {nB nN : ℕ}
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.constraintJacobianN c xB xN =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
        (fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN).toLinearMap)

#check (_root_.EqualityConstrained.reducedObjective :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (_ : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN)),
    ℝ)

#check (_root_.EqualityConstrained.reducedObjective_eq :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.EqualityConstrained.reducedObjective f xBMap xN = f (xBMap xN) xN)

#check (_root_.EqualityConstrained.reducedConstraint :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN)),
    EuclideanSpace ℝ (Fin nB))

#check (_root_.EqualityConstrained.reducedConstraint_eq :
  ∀ {nB nN : ℕ}
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.EqualityConstrained.reducedConstraint c xBMap xN = c (xBMap xN) xN)

#check (_root_.EqualityConstrained.reducedLagrangian :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN)),
    ℝ)

#check (_root_.EqualityConstrained.reducedLagrangian_eq :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (lam : EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.EqualityConstrained.reducedLagrangian f c lam xBMap xN =
      _root_.EqualityConstrained.reducedObjective f xBMap xN - inner ℝ lam (_root_.EqualityConstrained.reducedConstraint c xBMap xN))

#check (_root_.EqualityConstrained.reducedGradient :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (_ : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN)),
    EuclideanSpace ℝ (Fin nN))

#check (_root_.EqualityConstrained.reducedGradient_eq :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.EqualityConstrained.reducedGradient f xBMap xN = gradient (_root_.EqualityConstrained.reducedObjective f xBMap) xN)

/- Multiplier formula (11.2.13). -/
#check (_root_.EqualityConstrained.reducedMultiplier :
  ∀ {nB nN : ℕ}
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (_ : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (_ : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (_ : EuclideanSpace ℝ (Fin nN)),
    EuclideanSpace ℝ (Fin nB))

#check (_root_.EqualityConstrained.reducedMultiplier_eq :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN)),
    _root_.EqualityConstrained.reducedMultiplier f c xBMap xN =
      Matrix.toEuclideanLin
        ((((_root_.constraintJacobianB c (xBMap xN) xN).transpose)⁻¹) :
          Matrix (Fin nB) (Fin nB) ℝ)
        (_root_.partialGradientB f (xBMap xN) xN))

#check (_root_.EqualityConstrained.basicVariableJacobian_apply :
  ∀ {nB nN : ℕ}
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (v : EuclideanSpace ℝ (Fin nN)),
    Matrix.toEuclideanLin (_root_.EqualityConstrained.basicVariableJacobian xBMap xN) v =
      fderiv ℝ xBMap xN v)

#check (_root_.EqualityConstrained.constraintJacobianB_apply :
  ∀ {nB nN : ℕ}
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (v : EuclideanSpace ℝ (Fin nB)),
    Matrix.toEuclideanLin (_root_.constraintJacobianB c xB xN) v =
      fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB v)

#check (_root_.EqualityConstrained.constraintJacobianN_apply :
  ∀ {nB nN : ℕ}
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (v : EuclideanSpace ℝ (Fin nN)),
    Matrix.toEuclideanLin (_root_.constraintJacobianN c xB xN) v =
      fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN v)

#check (_root_.EqualityConstrained.lagrangianPartialGradientB_eq :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (lam : EuclideanSpace ℝ (Fin nB)) (xB : EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (_ : DifferentiableAt ℝ (Function.uncurry f) (xB, xN))
    (_ : DifferentiableAt ℝ (Function.uncurry c) (xB, xN)),
    _root_.partialGradientB
        (fun yB yN ↦ f yB yN - inner ℝ lam (c yB yN))
        xB
        xN =
      _root_.partialGradientB f xB xN -
        Matrix.toEuclideanLin
          (((_root_.constraintJacobianB c xB xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
          lam)

#check (_root_.EqualityConstrained.lagrangianPartialGradientN_eq :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (lam : EuclideanSpace ℝ (Fin nB)) (xB : EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (_ : DifferentiableAt ℝ (Function.uncurry f) (xB, xN))
    (_ : DifferentiableAt ℝ (Function.uncurry c) (xB, xN)),
    _root_.partialGradientN
        (fun yB yN ↦ f yB yN - inner ℝ lam (c yB yN))
        xB
        xN =
      _root_.partialGradientN f xB xN -
        Matrix.toEuclideanLin
          (((_root_.constraintJacobianN c xB xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
          lam)

#check (_root_.EqualityConstrained.basicVariableConstraintJacobianRelation_untransposed :
  ∀ {nB nN : ℕ}
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (_ : DifferentiableAt ℝ xBMap xN)
    (_ : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (_ : ∀ᶠ yN in nhds xN, _root_.EqualityConstrained.reducedConstraint c xBMap yN = 0),
    (_root_.constraintJacobianB c (xBMap xN) xN) * _root_.EqualityConstrained.basicVariableJacobian xBMap xN +
      _root_.constraintJacobianN c (xBMap xN) xN =
        0)

/- Reduced-gradient chain rule (11.2.8). -/
#check (_root_.EqualityConstrained.reducedGradient_eq_partialGradientN_add_basicVariableContribution :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (_ : DifferentiableAt ℝ xBMap xN)
    (_ : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN)),
    _root_.EqualityConstrained.reducedGradient f xBMap xN =
      _root_.partialGradientN f (xBMap xN) xN +
        Matrix.toEuclideanLin
          (((_root_.EqualityConstrained.basicVariableJacobian xBMap xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
          (_root_.partialGradientB f (xBMap xN) xN))

/- Transposed feasibility relation (11.2.9). -/
#check (_root_.EqualityConstrained.basicVariableConstraintJacobianRelation :
  ∀ {nB nN : ℕ}
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (_ : DifferentiableAt ℝ xBMap xN)
    (_ : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (_ : ∀ᶠ yN in nhds xN, _root_.EqualityConstrained.reducedConstraint c xBMap yN = 0),
    ((_root_.EqualityConstrained.basicVariableJacobian xBMap xN).transpose *
        (_root_.constraintJacobianB c (xBMap xN) xN).transpose) +
      (_root_.constraintJacobianN c (xBMap xN) xN).transpose =
        0)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Definition_11_2_extra_1.lean: Closed reduced-gradient formula (11.2.10). -/
#check (_root_.EqualityConstrained.reducedGradient_eq_partialGradientN_sub_constraintTerm :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (_ : DifferentiableAt ℝ xBMap xN)
    (_ : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN))
    (_ : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (_ : ∀ᶠ yN in nhds xN, _root_.EqualityConstrained.reducedConstraint c xBMap yN = 0)
    (_ : IsUnit ((_root_.constraintJacobianB c (xBMap xN) xN).transpose)),
    _root_.EqualityConstrained.reducedGradient f xBMap xN =
      _root_.partialGradientN f (xBMap xN) xN -
        Matrix.toEuclideanLin
          ((((_root_.constraintJacobianN c (xBMap xN) xN).transpose) *
              ((_root_.constraintJacobianB c (xBMap xN) xN).transpose)⁻¹) :
            Matrix (Fin nN) (Fin nB) ℝ)
          (_root_.partialGradientB f (xBMap xN) xN))

/- Reduced Lagrangian gradient (11.2.11) with the multiplier equation (11.2.12). -/
#check (_root_.EqualityConstrained.reducedGradient_eq_reducedLagrangianGradient :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (lam : EuclideanSpace ℝ (Fin nB))
    (_ : DifferentiableAt ℝ xBMap xN)
    (_ : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN))
    (_ : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (_ : ∀ᶠ yN in nhds xN, _root_.EqualityConstrained.reducedConstraint c xBMap yN = 0)
    (_ :
      _root_.partialGradientB f (xBMap xN) xN =
        Matrix.toEuclideanLin
          (((_root_.constraintJacobianB c (xBMap xN) xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
          lam),
    _root_.EqualityConstrained.reducedGradient f xBMap xN =
      gradient (_root_.EqualityConstrained.reducedLagrangian f c lam xBMap) xN)

#check (_root_.EqualityConstrained.basicConstraintTranspose_reducedMultiplier_eq_partialGradientB :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (_ : IsUnit ((_root_.constraintJacobianB c (xBMap xN) xN).transpose)),
    Matrix.toEuclideanLin
      (((_root_.constraintJacobianB c (xBMap xN) xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
      (_root_.EqualityConstrained.reducedMultiplier f c xBMap xN) =
        _root_.partialGradientB f (xBMap xN) xN)

/- Basic block of the gradient in (11.2.14) with multiplier (11.2.13). -/
#check (_root_.EqualityConstrained.reducedMultiplier_partialGradientB_lagrangian_eq_zero :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (_ : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN))
    (_ : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (_ : IsUnit ((_root_.constraintJacobianB c (xBMap xN) xN).transpose)),
    _root_.partialGradientB
        (fun yB yN ↦
          f yB yN - inner ℝ (_root_.EqualityConstrained.reducedMultiplier f c xBMap xN) (c yB yN))
        (xBMap xN)
        xN =
      0)

/- Nonbasic block of the gradient in (11.2.14) with multiplier (11.2.13). -/
#check (_root_.EqualityConstrained.reducedMultiplier_partialGradientN_lagrangian_eq_reducedGradient :
  ∀ {nB nN : ℕ}
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (_ : DifferentiableAt ℝ xBMap xN)
    (_ : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN))
    (_ : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (_ : ∀ᶠ yN in nhds xN, _root_.EqualityConstrained.reducedConstraint c xBMap yN = 0)
    (_ : IsUnit ((_root_.constraintJacobianB c (xBMap xN) xN).transpose)),
    _root_.partialGradientN
        (fun yB yN ↦
          f yB yN - inner ℝ (_root_.EqualityConstrained.reducedMultiplier f c xBMap xN) (c yB yN))
        (xBMap xN)
        xN =
      _root_.EqualityConstrained.reducedGradient f xBMap xN)
