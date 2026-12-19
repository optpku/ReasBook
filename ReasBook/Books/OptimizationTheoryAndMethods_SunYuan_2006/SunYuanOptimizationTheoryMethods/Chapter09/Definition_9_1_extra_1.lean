/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_extra_5
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Optimization.Problems.QuadraticProgram
import Mathlib.Tactic.Recall

noncomputable section

-- Semantic recall: `Matrix.PosSemidef` and `Matrix.PosDef` give the canonical matrix-positivity
-- API, while Chapter 8 already owns both the standard constrained optimization presentation and
-- the convex-programming owner used here. This file therefore keeps the source-facing
-- matrix-based quadratic-program owner and bridges it to the Chapter 8/Chapter 1 APIs instead of
-- re-declaring that public surface.

section

variable {n me mi : ℕ}

#check @_root_.QuadraticProgram

namespace QuadraticProgram

#check @_root_.QuadraticProgram.objective

#check @_root_.QuadraticProgram.objective_eq

#check @_root_.QuadraticProgram.feasibleSet

/-- Feasibility in a quadratic program is membership in its feasible set. -/
@[simp] theorem mem_iff (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasibleSet ↔
      P.Aeq.mulVec x = P.beq ∧ ∀ i : Fin mi, P.bineq i ≤ (P.Aineq.mulVec x) i :=
  Iff.rfl

#check @_root_.QuadraticProgram.mem_feasibleSet_iff

#check @_root_.QuadraticProgram.standardConstraint

#check @_root_.QuadraticProgram.standardConstraint_castAdd_eq

#check @_root_.QuadraticProgram.standardConstraint_natAdd_eq

#check @_root_.QuadraticProgram.toStandardConstrainedOptimizationProblem

#check @_root_.QuadraticProgram.toStandardConstrainedOptimizationProblem_feasibleSet

/-- Forgetting further to the Chapter 1 owner reuses the canonical Chapter 8 bridge. -/
abbrev toConstrainedOptimizationProblem (P : QuadraticProgram n me mi) :
    ConstrainedOptimizationProblem n (me + mi)
      P.toStandardConstrainedOptimizationProblem.eqIndices
      P.toStandardConstrainedOptimizationProblem.ineqIndices :=
  P.toStandardConstrainedOptimizationProblem.toConstrainedOptimizationProblem

/-- A Euclidean-space point is feasible for the Chapter 1 bridge exactly when it is feasible for
the original quadratic program. -/
theorem mem_toConstrainedOptimizationProblem_iff
    (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n)) :
      (EuclideanSpace.equiv (Fin n) ℝ) x ∈ P.toConstrainedOptimizationProblem ↔
      x ∈ P.feasibleSet := by
  change
        x ∈ (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹'
            P.toStandardConstrainedOptimizationProblem.feasibleSet ↔
        x ∈ P.feasibleSet
  rw [QuadraticProgram.toStandardConstrainedOptimizationProblem_feasibleSet]

/-- Helper for Chapter09 Definition 9.1-extra-1: an affine scalar map is concave on `Set.univ`.
-/
lemma affineMapConcaveOnUniv {n : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  -- Rewrite the affine combination through `lineMap`, where affine maps preserve the segment.
  refine le_of_eq ?_
  have ha' : a = 1 - b := by
    linarith
  calc
    a * f x + b * f y = AffineMap.lineMap (f x) (f y) b := by
      simp [AffineMap.lineMap_apply_module, ha']
    _ = f (AffineMap.lineMap x y b) := by
      rw [← f.apply_lineMap]
    _ = f (a • x + b • y) := by
      simp [AffineMap.lineMap_apply_module, ha']

#check @_root_.QuadraticProgram.objectiveTransport_eq

#check @_root_.QuadraticProgram.standardConstraint_affine

recall _root_.QuadraticProgram.standardConstraint_concave (P : QuadraticProgram n me mi) (i : Fin (me + mi)) :
    ConcaveOn ℝ Set.univ (P.toConstrainedOptimizationProblem.constraint i)

/-- Helper for Chapter09 Definition 9.1-extra-1: the quadratic objective satisfies the standard
weighted expansion with remainder governed by `dotProduct (x - y) (P.G.mulVec (x - y))`. -/
lemma objective_combo_sub_eq
    (P : QuadraticProgram n me mi) (a b : ℝ) (hab : a + b = 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    P.objective (a • x + b • y) =
      a * P.objective x + b * P.objective y -
        (a * b / 2) * dotProduct (x - y) (P.G.mulVec (x - y)) := by
  have hxy : dotProduct x (P.G.mulVec y) = dotProduct y (P.G.mulVec x) := by
    simpa [P.hG_symm.eq] using
      Matrix.dotProduct_transpose_mulVec (A := P.G) (x := x) (y := y)
  have hb : b = 1 - a := by
    linarith
  subst hb
  -- Expand the quadratic expression and collapse the symmetric cross terms.
  simp [QuadraticProgram.objective, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_neg,
    sub_eq_add_neg, hxy]
  ring_nf

#check @_root_.QuadraticProgram.posSemidef_of_convexOnObjective

#check @_root_.QuadraticProgram.toStandardConstrainedOptimizationProblem_isQuadraticProgramming

#check @_root_.QuadraticProgram.convex_feasibleSet

#check @_root_.QuadraticProgram.convexOn_objective_of_posSemidef

/-- Chapter09 Definition 9.1-extra-1: if `G` is positive semidefinite, then the Chapter 1
bridge of `P` is a convex programming problem in the canonical Chapter 8 sense. This packages
the source convex-QP clause into the repository owner
`ConstrainedOptimizationProblem.IsConvexProgramming`. -/
theorem toConstrainedOptimizationProblem_isConvexProgramming_of_posSemidef
    (P : QuadraticProgram n me mi) (hG : P.G.PosSemidef) :
    P.toConstrainedOptimizationProblem.IsConvexProgramming := by
  refine ConstrainedOptimizationProblem.isConvexProgramming_of_convexOn_of_eq_affine_of_ineq_concave
    P.toConstrainedOptimizationProblem ?_ ?_ ?_
  · -- Transport convexity of the Euclidean-space objective to the `Fin n → ℝ` presentation.
    change ConvexOn ℝ Set.univ (P.objective ∘ ⇑(EuclideanSpace.equiv (Fin n) ℝ).symm)
    simpa using
      (P.convexOn_objective_of_posSemidef hG).comp_affineMap
        ((EuclideanSpace.equiv (Fin n) ℝ).symm.toAffineMap)
  · intro i hi
    change ∃ c : (Fin n → ℝ) →ᵃ[ℝ] ℝ,
      P.toStandardConstrainedOptimizationProblem.constraint i = c
    exact P.standardConstraint_affine i
  · intro i hi
    simpa [QuadraticProgram.toConstrainedOptimizationProblem] using!
      P.standardConstraint_concave i

#check @_root_.QuadraticProgram.isMinOn_of_isLocalMinOn_of_posSemidef

#check @_root_.QuadraticProgram.strictConvexOn_objective_of_posDef

#check @_root_.QuadraticProgram.isMinOn_of_isLocalMinOn_of_posDef

#check @_root_.QuadraticProgram.eq_of_isMinOn_of_posDef

#check @_root_.QuadraticProgram.not_convexOn_objective_of_indefinite

end QuadraticProgram

end
