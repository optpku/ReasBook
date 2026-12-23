/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_4_3_1.Slice
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Center

/-! # Transporting feasibility and costs between the kernel and the LP -/

noncomputable section

namespace LPBarrier

variable {m n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Eₘ" => EuclideanSpace ℝ (Fin m)

variable (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (c u : EuclideanSpace ℝ (Fin n))

local notation "K" => LinearMap.ker A.toEuclideanLin
local notation "P" => linearOptimizationProblemWithNonnegativityConstraints A b c
local notation "S" => linearOptimizationProblemWithNonnegativityConstraintsStrictFeasibleSet A b

/-- Restriction of the cost covector to the tangent space, represented by its gradient. -/
def cost : K := (K).orthogonalProjectionOnto c

theorem cost_eq (y : K) :
    inner ℝ (cost A c) y = inner ℝ c (lift K u y) - inner ℝ c u := by
  rw [cost, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, lift_apply, inner_add_right]
  ring

variable {b u}

theorem origin_mem (hu : u ∈ S) : (0 : K) ∈ domain K u := by
  change u + ((0 : K) : Eₙ) ∈ EuclideanSpace.positiveOrthant n
  rw [Submodule.coe_zero, add_zero]
  exact hu.1

theorem lift_strict (hu : u ∈ S) {y : K} (hy : y ∈ domain K u) : lift K u y ∈ S := by
  refine ⟨hy, ?_⟩
  rw [lift_apply, map_add, LinearMap.mem_ker.mp y.2, add_zero]
  exact hu.2

theorem lift_closed (hu : u ∈ S) {y : K} (hy : y ∈ closure (domain K u)) :
    lift K u y ∈ (P).equalityFeasibleSet := by
  rw [PrimalEqualityConstrainedProblem.mem_equalityFeasibleSet_iff]
  refine ⟨?_, ?_⟩
  · exact fun i => closure_subset K u hy i
  · change A.toEuclideanLin (u + (y : Eₙ)) = b
    rw [map_add, LinearMap.mem_ker.mp y.2, add_zero]
    exact hu.2

theorem lift_surjective (hu : u ∈ S) {v : Eₙ} (hv : v ∈ (P).equalityFeasibleSet) :
    ∃ y ∈ closure (domain K u), lift K u y = v := by
  have h₁ : ∀ i, 0 ≤ v i := hv.1
  have h₂ : A.toEuclideanLin v = b := hv.2
  have h₃ : A.toEuclideanLin u = b := hu.2
  let y : K := ⟨v-u, LinearMap.mem_ker.mpr (by rw [map_sub, h₂, h₃, sub_self])⟩
  have he : lift K u y = v := by
    change u + (v-u) = v
    abel
  refine ⟨y, mem_closure K u hu.1 ?_, he⟩
  intro i
  change 0 ≤ (lift K u y) i
  rw [he]
  exact h₁ i

theorem center (hu : u ∈ S)
    (hm : IsMinOn (standardLogarithmicBarrierAmbient n) S u) :
    IsMinOn (barrier K u) (domain K u) 0 := by
  intro y hy
  change standardLogarithmicBarrierAmbient n (lift K u 0) ≤
    standardLogarithmicBarrierAmbient n (lift K u y)
  rw [lift_apply, Submodule.coe_zero, add_zero]
  exact hm (lift_strict A hu hy)

/-- The LP optimal value shifts by a constant under the affine parameterization. -/
theorem optimum (hu : u ∈ S) {v : Eₙ} (hv : v ∈ (P).equalityFeasibleSet)
    (hm : IsMinOn (fun x => inner ℝ c x) (P).equalityFeasibleSet v) :
    IsBarrierPathFollowingOptimalValue (cost A c) (domain K u)
      (inner ℝ c v - inner ℝ c u) := by
  apply IsLeast.isGLB
  constructor
  · obtain ⟨y, hy, he⟩ := lift_surjective A c hu hv
    exact ⟨y, hy, (cost_eq A c u y).trans (by rw [he])⟩
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [cost_eq A c u]
    exact sub_le_sub (hm (lift_closed A c hu hy)) le_rfl

end LPBarrier
