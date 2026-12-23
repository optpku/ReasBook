/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Lemma_9_4_3
import Mathlib.Tactic.Recall

noncomputable section
section Chapter09Lemma943
variable {n me mi : ℕ}
namespace QuadraticProgram

-- S-065-L32
recall _root_.QuadraticProgram.ActiveSetMethod.satisfies9430_iff {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₀ : ℕ) :
    ActiveSetMethod.satisfies9430 A k₀ ↔
      ∀ ⦃k : ℕ⦄, k₀ ≤ k → P.objective (A.x (k + 1)) = P.objective (A.x k)

-- S-065-L61
recall _root_.QuadraticProgram.ActiveSetMethod.satisfies9435_iff {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) :
    ActiveSetMethod.satisfies9435 A k₁ k₂ ↔
      A.active k₁ ∧ A.direction k₁ = 0 ∧ A.active k₂ ∧ A.direction k₂ = 0

-- S-065-L69
recall _root_.QuadraticProgram.ActiveSetMethod.workingSet_succ_eq_erase_of_satisfies9435 {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₀ k₁ k₂ : ℕ}
    (hk₀₁ : k₀ < k₁)
    (hk₁₂ : k₁ < k₂)
    (h9430 : ActiveSetMethod.satisfies9430 A k₀)
    (h9435 : ActiveSetMethod.satisfies9435 A k₁ k₂)
    (h9436 : ActiveSetMethod.satisfies9436 A k₁ k₂)
    (h9437 : ActiveSetMethod.satisfies9437 A k₁ k₂) :
    A.workingSet (k₁ + 1) = (A.workingSet k₁).erase (A.leavingIndex k₁)

-- S-065-L85
recall _root_.QuadraticProgram.ActiveSetMethod.satisfies9436_iff {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) :
    ActiveSetMethod.satisfies9436 A k₁ k₂ ↔
      ∀ ⦃k : ℕ⦄, k₁ < k → k < k₂ → A.direction k ≠ 0

-- S-065-L99
recall _root_.QuadraticProgram.ActiveSetMethod.sourceWorkingSet_def {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k : ℕ) :
    ActiveSetMethod.sourceWorkingSet A k =
      Finset.univ.image Sum.inl ∪ (A.workingSet k).image Sum.inr

-- S-065-L106
recall _root_.QuadraticProgram.ActiveSetMethod.sourceWorkingSet_ne_iff {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₁ k₂ : ℕ} :
    ActiveSetMethod.sourceWorkingSet A k₂ ≠ ActiveSetMethod.sourceWorkingSet A k₁ ↔
      A.workingSet k₂ ≠ A.workingSet k₁

-- S-065-L119
recall _root_.QuadraticProgram.ActiveSetMethod.satisfies9437_iff {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) :
    ActiveSetMethod.satisfies9437 A k₁ k₂ ↔
      k₁ + 1 < k₂

-- S-065-L132
recall _root_.QuadraticProgram.ActiveSetMethod.sourceWorkingSet_ne_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₀ k₁ k₂ : ℕ}
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet
            (EuclideanSpace.equiv (Fin n) ℝ (A.x k))))
    (hk₀₁ : k₀ < k₁)
    (hk₁₂ : k₁ < k₂)
    (h9430 : ActiveSetMethod.satisfies9430 A k₀)
    (h9435 : ActiveSetMethod.satisfies9435 A k₁ k₂)
    (h9436 : ActiveSetMethod.satisfies9436 A k₁ k₂)
    (h9437 : ActiveSetMethod.satisfies9437 A k₁ k₂) :
    ActiveSetMethod.sourceWorkingSet A k₂ ≠ ActiveSetMethod.sourceWorkingSet A k₁

-- S-065-L145
recall _root_.QuadraticProgram.ActiveSetMethod.workingSet_ne_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₀ k₁ k₂ : ℕ}
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet
            (EuclideanSpace.equiv (Fin n) ℝ (A.x k))))
    (hk₀₁ : k₀ < k₁)
    (hk₁₂ : k₁ < k₂)
    (h9430 : ActiveSetMethod.satisfies9430 A k₀)
    (h9435 : ActiveSetMethod.satisfies9435 A k₁ k₂)
    (h9436 : ActiveSetMethod.satisfies9436 A k₁ k₂)
    (h9437 : ActiveSetMethod.satisfies9437 A k₁ k₂) :
    A.workingSet k₂ ≠ A.workingSet k₁

end QuadraticProgram
end Chapter09Lemma943
end
