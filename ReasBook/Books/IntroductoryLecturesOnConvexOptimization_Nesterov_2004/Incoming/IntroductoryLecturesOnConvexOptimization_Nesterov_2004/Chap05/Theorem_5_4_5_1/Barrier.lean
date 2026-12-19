/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_3_1_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_4_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_4_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_3_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.UnitOutput
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_6

/-!
# Shared barrier calculus for (5.4.17)–(5.4.19)
-/

noncomputable section

namespace EllipsoidBarrier

open Matrix StrictPositiveSemidefiniteCone
open scoped BigOperators Gradient RealInnerProductSpace RealSymmetricMatrixSpace

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "SymmMat" => 𝕊^n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Evaluate a shape on one fixed vector. -/
def atPoint (w : E) : SymmMat →ₗ[ℝ] E where
  toFun H := (H : Mat).toEuclideanLin w
  map_add' H K := by
    change ((H : Mat) + (K : Mat)).toEuclideanLin w = _
    rw [map_add]
    rfl
  map_smul' r H := by
    change (r • (H : Mat)).toEuclideanLin w = _
    rw [map_smul]
    rfl

theorem add_family [Fintype ι] {D : Set X} {f : X → ℝ} {ν κ : NNReal}
    (base : IsSelfConcordantBarrierOnWith D ν f)
    (S : ι → Set X) (g : ι → X → ℝ)
    (hg : ∀ i, IsSelfConcordantBarrierOnWith (S i) κ (g i)) :
    IsSelfConcordantBarrierOnWith {x | x ∈ D ∧ ∀ i, x ∈ S i}
      (ν + Fintype.card ι * κ) (fun x => f x + ∑ i, g i x) := by
  classical
  suffices h : ∀ s : Finset ι, IsSelfConcordantBarrierOnWith
      {x | x ∈ D ∧ ∀ i ∈ s, x ∈ S i} (ν + s.card * κ) (fun x => f x + ∑ i ∈ s, g i x) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using base
  | @insert i s hi ih =>
    convert! ih.add (hg i) using 1
    · ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.forall_mem_insert]
      tauto
    · rw [Finset.card_insert_of_notMem hi]
      push_cast
      ring
    · funext x
      rw [Pi.add_apply, Finset.sum_insert hi]
      ring

theorem determinant (H : X →ₗ[ℝ] SymmMat) (t : X →ₗ[ℝ] ℝ) :
    IsSelfConcordantBarrierOnWith
      {x | H x ∈ (𝕊^n₊₊ : Set SymmMat) ∧ 0 < t x - logDetBarrierAmbient n (H x)}
      (n + 1)
      (fun x => logDetBarrierAmbient n (H x) -
        Real.log (t x - logDetBarrierAmbient n (H x))) := by
  let lift := (WithLp.linearEquiv 2 ℝ (SymmMat × ℝ)).symm.toLinearMap.comp (H.prod t)
  have he := (epigraphLogBarrier_isSelfConcordantBarrierOnWith
    (negativeLogDet_isSelfConcordantBarrierOnWith_positiveSemidefiniteCone n)).comp_affineMap
      lift.toAffineMap
  convert! he using 1
  · ext x
    change (_ ∧ 0 < _ - _) ↔ (H x ∈ (𝕊^n₊₊ : Set SymmMat) ∧
      logDetBarrierAmbient n (H x) < t x)
    rw [sub_pos]
  · funext x
    exact (epigraphLogBarrier_apply (logDetBarrierAmbient n) (H x, t x)).symm

theorem linear_slack (r : ℝ) (L : X →ₗ[ℝ] ℝ) :
    IsSelfConcordantBarrierOnWith {x | 0 < r - L x} 1 (fun x => -Real.log (r - L x)) := by
  let g : X →ᵃ[ℝ] ℝ := {
    toFun := fun x => r - L x
    linear := -L
    map_vadd' := by intros; simp; ring }
  exact negLog_isSelfConcordantBarrierOnWith_nonnegativeRay.comp_affineMap g

theorem cone_slack (r : ℝ) (L : X →ₗ[ℝ] ℝ) (A : X →ₗ[ℝ] E) :
    IsSelfConcordantBarrierOnWith {x | ‖A x‖ < r - L x} 2
      (fun x => secondOrderConeBarrier (A x, r - L x)) := by
  let g : X →ᵃ[ℝ] WithLp 2 (E × ℝ) := {
    toFun := fun x => WithLp.toLp 2 (A x, r - L x)
    linear := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp (A.prod (-L))
    map_vadd' := by
      intro p v
      change WithLp.toLp 2 (A (v + p), r - L (v + p)) =
        WithLp.toLp 2 (A v + A p, -L v + (r - L p))
      rw [map_add, map_add]
      congr 2
      ring }
  have hs := secondOrderConeBarrier_isSelfConcordantBarrierOnWith.comp_affineMap g
  convert! hs using 1
  ext x
  exact (mem_interior_secondOrderCone_iff (A x, r - L x)).symm

theorem ball_slack (A : X →ₗ[ℝ] E) :
    IsSelfConcordantBarrierOnWith {x | 0 < 1 - ‖A x‖ ^ 2} 1
      (fun x => -Real.log (1 - ‖A x‖ ^ 2)) := by
  let B := (2 : ℝ) • ContinuousLinearMap.id ℝ E
  have hB : ∀ u : E, 0 ≤ inner ℝ u (B u) := by
    intro u
    simp only [B, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  have hs := (negLog_concaveQuadratic_isSelfConcordantBarrierOnWith 1 0 B hB).comp_affineMap
    A.toAffineMap
  have he (x : X) : 1 + inner ℝ (0 : E) (A x) - 1 / 2 * inner ℝ (B (A x)) (A x) =
      1 - ‖A x‖ ^ 2 := by
    simp only [B, inner_zero_left, add_zero, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  convert! hs using 1
  · ext x
    exact (iff_of_eq (congrArg (fun u : ℝ => 0 < u) (he x).symm))
  · funext x
    exact congrArg (fun u : ℝ => -Real.log u) (he x).symm

end EllipsoidBarrier

end
