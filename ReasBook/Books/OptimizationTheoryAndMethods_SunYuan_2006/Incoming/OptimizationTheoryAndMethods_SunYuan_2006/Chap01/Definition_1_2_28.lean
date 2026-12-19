/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_21
import ReasLib.Analysis.Normed.DirectionalContinuity
import ReasLib.Analysis.Calculus.Gateaux.LineDeriv
import ReasLib.Analysis.Calculus.Gateaux.Continuity
import ReasLib.Analysis.Calculus.Gateaux.Segment
import ReasLib.Analysis.Calculus.Gateaux.Integral
import ReasLib.Analysis.Calculus.Gateaux.Holder
import ReasLib.Analysis.Calculus.Gateaux.Counterexample
import ReasLib.Analysis.Calculus.Gateaux.Euclidean

open scoped Interval

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_28.lean
Definition 1.2.28. Fréchet differentiability at x with derivative A controls the
first-order remainder based at x. DifferentiableAt asserts existence of such a
derivative. Strong (strict) Fréchet differentiability controls the remainder of
the increment between two points as both approach x, with the same map A.
-/
#check (@_root_.HasFDerivAt :
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G], (E → G) → (E →L[𝕜] G) → E → Prop)

#check (@_root_.DifferentiableAt :
  ∀ (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G], (E → G) → E → Prop)

#check (@_root_.HasStrictFDerivAt :
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G], (E → G) → (E →L[𝕜] G) → E → Prop)

/- One continuous linear map gives all within-set line derivatives at the base point. -/
#check (@_root_.IsGateauxDerivativeWithinAt :
  ∀ (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G], Set E → (E → G) → E → (E →L[𝕜] G) → Prop)

/- Gâteaux differentiability on an open set includes membership and existence of that map. -/
#check (@_root_.GateauxDifferentiableOnOpenAt :
  ∀ (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G], Set E → (E → G) → E → Prop)

/- The line test uses the parameters that keep the line in the domain. -/
#check (@_root_.AlongLineWithinAt :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*},
    ((ℝ → G) → Set ℝ → ℝ → Prop) → Set E → (E → G) → E → Prop)

/- Directional hemicontinuity from Definition 1.2.21 is the Euclidean within-set continuity test. -/
#check (@_root_.DirectionalHemicontinuousWithinAt :
  ∀ {n m : ℕ}, Set (EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) → Prop)

/- Chapter01 Definition 1.2.28 (1) Continuity at x implies directional hemicontinuity on the whole space. -/
#check (@_root_.alongLineWithinAt_univ_of_continuousAt :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G]
    (F : E → G) (x : E) (hF : ContinuousAt F x),
    AlongLineWithinAt ContinuousWithinAt Set.univ F x)

/- Chapter01 Definition 1.2.28 (2) Gâteaux differentiability on an open set at x implies directional hemicontinuity there. -/
#check (@_root_.alongLineWithinAt_of_gateauxDifferentiableWithinAt :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set E} {F : E → G} {x : E}
    (hG : GateauxDifferentiableOnOpenAt ℝ D F x),
    AlongLineWithinAt ContinuousWithinAt D F x)

/- Chapter01 Definition 1.2.28 (3) Fréchet differentiability at x implies continuity at x. -/
#check (@_root_.HasFDerivAt.continuousAt :
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] {F : E → G} {A : E →L[𝕜] G} {x : E}
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd G] [ContinuousSMul 𝕜 G],
    HasFDerivAt F A x → ContinuousAt F x)

/- Chapter01 Definition 1.2.28 (4) Strict Fréchet differentiability implies Fréchet differentiability with the same map. -/
#check (@_root_.HasStrictFDerivAt.hasFDerivAt :
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] {F : E → G} {A : E →L[𝕜] G} {x : E},
    HasStrictFDerivAt F A x → HasFDerivAt F A x)

/- Chapter01 Definition 1.2.28 (5) Fréchet differentiability implies Gâteaux differentiability at x in an open set. -/
#check (@_root_.gateauxDifferentiableWithinAt_of_hasFDerivAt :
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {D : Set E} {F : E → G} {A : E →L[𝕜] G} {x : E}
    (hD_open : IsOpen D)
    (hx : x ∈ D)
    (hF : HasFDerivAt F A x),
    GateauxDifferentiableOnOpenAt 𝕜 D F x)

/- Chapter01 Definition 1.2.28 (6) Gâteaux differentiability need not imply Fréchet differentiability. -/
#check (_root_.exists_gateauxDifferentiableAt_not_hasFDerivAt :
  ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1),
      GateauxDifferentiableOnOpenAt ℝ Set.univ F 0 ∧
      ¬ DifferentiableAt ℝ F 0)

/- Chapter01 Definition 1.2.28 (7) A Gâteaux derivative field continuous on an open set gives the Fréchet derivative at every point. -/
#check (@_root_.hasFDerivAt_of_gateauxDerivative_continuousOn :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    (hD_open : IsOpen D)
    (hGateaux : ∀ x ∈ D, IsGateauxDerivativeWithinAt ℝ D F x (F' x))
    (hcont : ContinuousOn F' D),
    ∀ x ∈ D, HasFDerivAt F (F' x) x)

/- Chapter01 Definition 1.2.28 (8) When both derivatives exist at a point of an open set, they agree as linear maps. -/
#check (@_root_.gateauxDerivative_eq_fderiv :
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {D : Set E} {F : E → G} {A B : E →L[𝕜] G} {x : E}
    (hD_open : IsOpen D)
    (hx : x ∈ D)
    (hGateaux : IsGateauxDerivativeWithinAt 𝕜 D F x B)
    (hF : HasFDerivAt F A x),
    A = B)

/- Chapter01 Definition 1.2.28 (9) The common derivative in standard Euclidean bases gives the Jacobian entries. -/
#check (@_root_.jacobianMatrix_eq_gateauxDerivativeMatrix :
  ∀ {n m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D)
    (hx : x ∈ D)
    (hGateaux : IsGateauxDerivativeWithinAt ℝ D F x B)
    (hF : HasFDerivAt F A x),
    LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        A.toLinearMap =
      Matrix.of fun i j ↦ (B ((EuclideanSpace.basisFun (Fin n) ℝ) j)) i)

/- Chapter01 Definition 1.2.28 (10) Each output coordinate has its own mean-value parameter on the segment. -/
#check (@_root_.meanValue_exists_component_parameters :
  ∀ {n m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin m))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hx : x ∈ D)
    (hy : y ∈ D),
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, (F y - F x) i = (F' (x + (t i) • (y - x)) (y - x)) i)

/- Chapter01 Definition 1.2.28 (11) An operator norm bound along the segment controls the increment. -/
#check (@_root_.norm_image_sub_le_of_segment_fderiv_bound :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    {x y : E}
    {C : ℝ}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hx : x ∈ D)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' (x + t • (y - x))‖ ≤ C)
    (hy : y ∈ D),
    ‖F y - F x‖ ≤ C * ‖y - x‖)

/- Chapter01 Definition 1.2.28 (12) A bound on derivative deviation along the segment controls the linearization remainder. -/
#check (@_root_.norm_image_sub_sub_le_of_segment_fderiv_deviation_bound :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    {x y z : E}
    {C : ℝ}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ w ∈ D, IsGateauxDerivativeWithinAt ℝ D F w (F' w))
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' (z + t • (y - z)) - F' x‖ ≤ C)
    (hy : y ∈ D)
    (hz : z ∈ D),
    ‖F y - F z - F' x (y - z)‖ ≤ C * ‖y - z‖)

/- Chapter01 Definition 1.2.28 (13) For a complete codomain, a linewise continuous derivative field integrates to the segment increment. -/
#check (@_root_.segmentIntegral_eq_sub :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    {x y : E}
    [CompleteSpace G]
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hhemi : ∀ z ∈ D, AlongLineWithinAt ContinuousWithinAt D F' z)
    (hx : x ∈ D)
    (hy : y ∈ D),
    F y - F x = ∫ t in 0..1, F' (x + t • (y - x)) (y - x))

/- Chapter01 Definition 1.2.28 (14) For a (γ, p)-Hölder derivative field with p > 0, the Taylor remainder has coefficient γ/(p + 1). -/
#check (@_root_.holderRemainderBound :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    {x y : E}
    {γ p : NNReal}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hHolder : HolderOnWith γ p F' D)
    (hp : 0 < p)
    (hx : x ∈ D)
    (hy : y ∈ D),
    ‖F y - F x - F' x (y - x)‖ ≤
      ((γ : ℝ) / ((p : ℝ) + 1)) * Real.rpow ‖y - x‖ ((p : ℝ) + 1))
