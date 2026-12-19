/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.EscapePlane

/-! # Lifting a planar exact line search through a linear equality -/

noncomputable section

open Filter Real

namespace VariableEliminationMethod.Escape

abbrev B := EuclideanSpace ℝ (Fin 1)

structure Search where
  f : E → ℝ
  x : ℕ → E
  dir : ℕ → E
  t : ℕ → ℝ
  grad : ℕ → E
  actual : ∀ k, gradient f (x k) = grad k
  descent : ∀ k, inner ℝ (grad k) (dir k) < 0
  pos : ∀ k, 0 < t k
  next : ∀ k, x (k+1) = x k + t k • dir k
  exact_min : ∀ k (α : ℝ), 0 < α → f (x (k+1)) ≤ f (x k + α • dir k)

namespace Search

variable (A : Search)

lemma jacB (z : B) (q : E) :
    (constraintJacobianB (fun x _ => x) z q).transpose = 1 := by
  simp [constraintJacobianB, fderiv_fun_id]
  exact Module.Basis.toMatrix_self _

lemma jacN (z : B) (q : E) :
    (constraintJacobianN (fun x _ => x) z q).transpose = 0 := by
  simp [constraintJacobianN]

lemma partialB (z : B) (q : E) :
    partialGradientB (fun _ x => A.f x) z q = 0 := gradient_const _ _

lemma ray (k : ℕ) : IsFeasibleDirectionAt
    (variableEliminationReducedFeasibleSet {z : B × E | z.1 = 0} (fun _ => 0))
    (A.x k) (A.dir k) := by
  refine ⟨?_, 1, by norm_num, fun _ _ => rfl⟩
  intro h
  simpa [h] using A.descent k

/-- Constraint b = 0 in a third, independent coordinate. The reduced feasible
set is the entire plane. All Step 2 derivatives are the actual derivatives. -/
def run : @VariableEliminationMethod 1 2 where
  objective z := A.f z.2
  constraint := Prod.fst
  feasibleSet := {z | z.1 = 0}
  φ _ := 0
  ε := 0
  x1 := (0, A.x 1)
  active _ := True
  iterate k := (0, A.x k)
  basicJacobian _ := 1
  nonbasicJacobian _ := 0
  multiplier _ := 0
  reducedGradient := A.grad
  direction := A.dir
  stepSize := A.t
  constraint_eq_zero_iff_eq_phi _ _ := Iff.rfl
  epsilon_nonneg := le_rfl
  initialPoint_mem := rfl
  iterate_one := rfl
  active_one := trivial
  feasible _ _ _ := rfl
  iterate_compatible _ _ _ := rfl
  basicJacobian_nonsingular _ _ _ := by simp
  stepTwoSpec k _ _ := by
    refine ⟨(jacB 0 (A.x k)).symm, (jacN 0 (A.x k)).symm, ?_, ?_⟩
    · rw [map_zero]; exact A.partialB _ _
    · rw [map_zero, sub_zero]; exact (A.actual k).symm
  reducedGradient_eq_gradient k _ _ := (A.actual k).symm
  active_succ_iff k _ := by
    have h : A.grad k ≠ 0 := by
      intro he
      simpa [he] using A.descent k
    exact ⟨fun _ => ⟨trivial, norm_pos_iff.mpr h⟩, fun _ => trivial⟩
  direction_spec k _ _ := by
    refine ⟨A.ray k, ?_⟩
    change inner ℝ (gradient A.f (A.x k)) (A.dir k) < 0
    rw [A.actual]
    exact A.descent k
  stepSize_spec k _ _ := by
    refine ⟨A.ray k, ⟨A.pos k, rfl⟩, ?_⟩
    intro t ht
    change A.f (A.x k + A.t k • A.dir k) ≤ A.f (A.x k + t • A.dir k)
    rw [← A.next]
    exact A.exact_min k t ht.1
  iterate_succ k _ _ := congrArg (fun q : E => ((0:B), q)) (A.next k)

open scoped Matrix.Norms.Frobenius

lemma basic (z : B × E) : A.run.basicConstraintJacobianTransposeAt z = 1 :=
  jacB _ _

lemma nonbasic (z : B × E) : A.run.nonbasicConstraintJacobianTransposeAt z = 0 :=
  jacN _ _

lemma gram (z : B × E) : A.run.constraintGramAt z = 1 := by
  simp [constraintGramAt, basic, nonbasic]

lemma inverse_bounded : A.run.uniformlyBoundedConstraintGramInverse := by
  refine ⟨‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖, norm_nonneg _, ?_⟩
  intro z _
  simp [gram]

lemma multiplier_zero (k : ℕ) : A.run.sourceMultiplierAt k = 0 := by
  have h : partialGradientB (fun x y => A.run.objective (x, y))
      (A.run.iterate k).1 (A.run.iterate k).2 = 0 := A.partialB _ _
  simp [sourceMultiplierAt, h, nonbasic]

lemma residual (k : ℕ) : A.run.sourceStationarityResidualAt k = (0, A.grad k) := by
  have h : partialGradientB (fun x y => A.run.objective (x, y))
      (A.run.iterate k).1 (A.run.iterate k).2 = 0 := A.partialB _ _
  simp [sourceStationarityResidualAt, multiplier_zero, h]
  exact A.actual k

end Search

end VariableEliminationMethod.Escape
