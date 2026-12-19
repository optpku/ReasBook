/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_4_5_1.Feasibility
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.UnitOutput

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_5_1.Geometry

/-!
# Maximum volume inscribed ellipsoid with prescribed center (5.4.18)

Use the center of the unit penalty problem for initialization. The returned
point is the projection of the actual stopping iterate. The count below
measures the subsequent short steps.
-/

noncomputable section

namespace FixedCenterEllipsoid

open EllipsoidBarrier Matrix StrictPositiveSemidefiniteCone UnitPenaltyPath BarrierPathFollowingScheme
open scoped BigOperators Gradient RealInnerProductSpace RealSymmetricMatrixSpace

variable {m n : ℕ}
  (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin n))

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "SymmMat" => 𝕊^n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "𝒟" => circumscribedEllipsoidBarrierAmbientDomain a b v
local notation "F" => circumscribedEllipsoidBarrierAmbient a b v
local notation "P" => circumscribedEllipsoidOptimizationProblem a b v
local notation "cτ" => ((0 : SymmMat), (1 : ℝ))

local notation "Ambient" => SymmMat × ℝ

theorem barrier : IsSelfConcordantBarrierOnWith 𝒟 (m + n + 1) F := by
  let shape : Ambient →ₗ[ℝ] SymmMat := (LinearMap.fst ℝ SymmMat ℝ)
  let time : Ambient →ₗ[ℝ] ℝ := (LinearMap.snd ℝ SymmMat ℝ)
  let A (i : Fin m) : Ambient →ₗ[ℝ] E := ((atPoint (a i)).comp shape)
  let r (i : Fin m) := (b i - ⟪a i, v⟫) ^ 2
  let L (i : Fin m) : Ambient →ₗ[ℝ] ℝ := ((innerₗ E).flip (a i)).comp (A i)
  have hs := add_family (κ := 1) (determinant shape time)
    (fun i => {x | 0 < r i - L i x})
    (fun i x => -Real.log (r i - L i x))
    (fun i => linear_slack (r i) (L i))
  convert! hs using 1
  · ext ⟨H, τ⟩
    rw [mem_circumscribedEllipsoidBarrierAmbientDomain_iff]
    simp only [Set.mem_setOf_eq, and_assoc]
    <;> rfl
  · rw [Fintype.card_fin]; ring
  · funext ⟨H, τ⟩
    rw [circumscribedEllipsoidBarrierAmbient_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rfl

theorem closed_extension : ClosedConvexFunction (fenchelPrimalExtension 𝒟 F) := by
  let shape : Ambient →ₗ[ℝ] SymmMat := (LinearMap.fst ℝ SymmMat ℝ)
  let time : Ambient →ₗ[ℝ] ℝ := (LinearMap.snd ℝ SymmMat ℝ)
  let A (i : Fin m) : Ambient →ₗ[ℝ] E := ((atPoint (a i)).comp shape)
  let r (i : Fin m) := (b i - ⟪a i, v⟫) ^ 2
  let L (i : Fin m) : Ambient →ₗ[ℝ] ℝ := ((innerₗ E).flip (a i)).comp (A i)
  apply EllipsoidBarrier.closed (barrier a b v) shape time (fun i x => r i - L i x)
  · intro i
    exact continuous_const.sub (L i).continuous_of_finiteDimensional
  · rintro ⟨H, τ⟩ hx
    rw [mem_circumscribedEllipsoidBarrierAmbientDomain_iff] at hx
    exact hx
  · rintro ⟨H, τ⟩ _
    rw [circumscribedEllipsoidBarrierAmbient_apply]
    rfl
  · rintro ⟨H, τ⟩ hx hH hτ hi
    rw [mem_circumscribedEllipsoidBarrierAmbientDomain_iff]
    exact ⟨hH,hτ,hi⟩

theorem positive_hessian :
    HasPositiveDefiniteHessianOn 𝒟 F := by
  apply IsSelfConcordantOn.hasPositiveDefiniteHessianOn_of_no_affine_line
    ⟨1, (barrier a b v).toIsStandardSelfConcordantOn⟩
    (closedConvexFunction_fenchelPrimalExtension_iff.mp (closed_extension a b v)).1
  rintro ⟨H, τ⟩ ⟨K, δ⟩ hne h
  have hm (t : ℝ) := (mem_circumscribedEllipsoidBarrierAmbientDomain_iff a b v
    (H + t • K) (τ + t * δ)).mp (h t)
  obtain ⟨hK,hδ⟩ := epigraph_zero (fun t => ⟨(hm t).1, (hm t).2.1⟩)
  exact hne (by simp [hK, hδ])

/-- The fixed-center right hand sides give uniform upper bounds on the
quadratic slacks even when the strict slacks tend to zero. -/
theorem unitPenalty_bddBelow (hoptimal : (P).optimalValue ≠ ⊥) :
    BddBelow (centralPathPenaltyObjective cτ F 1 '' 𝒟) := by
  refine ⟨2 * (P).optimalValue.toReal + 1 - ∑ i, Real.log ((b i - ⟪a i, v⟫) ^ 2), ?_⟩
  rintro _ ⟨⟨H, τ⟩, hx, rfl⟩
  obtain ⟨hH, hτ, hs⟩ :=
    (mem_circumscribedEllipsoidBarrierAmbientDomain_iff a b v H τ).mp hx
  let G : 𝕊^n₊₊ := ⟨H, hH⟩
  have hfeas : (G, τ) ∈ (P).feasibleSet :=
    (ambientPointToFeasiblePoint a b v ⟨(H, τ), hx⟩).2
  have hlow : (P).optimalValue.toReal ≤ logDetBarrierAmbient n H := by
    apply lower_of_feasible (x := (G, logDetBarrierAmbient n H)) hoptimal
    rw [mem_circumscribedEllipsoidOptimizationProblem_feasibleSet_iff_formula] at hfeas ⊢
    exact ⟨by simp [G, toMatrix_def, logDetBarrierAmbient_apply], hfeas.2⟩
  have hslog : ∑ i, Real.log ((b i - ⟪a i, v⟫) ^ 2 -
      ⟪(H : Mat).toEuclideanLin (a i), a i⟫) ≤ ∑ i, Real.log ((b i - ⟪a i, v⟫) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => Real.log_le_log (hs i) (sub_le_self _ ?_)
    by_cases hi : a i = 0
    · simp [hi]
    · simpa [toMatrix_def, ambientPointShape] using (ambientPointShapeQuadraticForm_pos a b v ⟨(H, τ), hx⟩ hi).le
  rw [centralPathPenaltyObjective_apply, one_mul, inner_cτ_eq_tau,
    circumscribedEllipsoidBarrierAmbient_apply]
  dsimp only
  linarith only [unit_lower (R := 0) hτ hlow, hslog]

theorem strictly_feasible (ha : ∀ i, a i ≠ 0) (hv : v ∈ interior (innerLePolyhedron a b)) :
    Set.Nonempty 𝒟 := by
  obtain ⟨r,hr,hi⟩ := inside_ball a b v ha hv
  let H := r ^ 2 • (1 : SymmMat)
  refine ⟨(H,1 + logDetBarrierAmbient n H),?_⟩
  rw [mem_circumscribedEllipsoidBarrierAmbientDomain_iff]
  refine ⟨small_identity (r ^ 2) (by positivity),by linarith,fun i => ?_⟩
  unfold H
  rw [identity_action, real_inner_smul_left, real_inner_self_eq_norm_sq, ← mul_pow]
  exact sub_pos.mpr (pow_lt_pow_left₀ (hi i) (by positivity) (by decide))

theorem finite_value (hbounded : Bornology.IsBounded (innerLePolyhedron a b))
    (hv : v ∈ innerLePolyhedron a b) : (P).optimalValue ≠ ⊥ := by
  obtain ⟨M,hM⟩ := inscribed_bound hbounded
  apply finite_infimum P (-Real.log (M ^ 2))
  rintro ⟨H,τ⟩ hx
  have he := (mem_circumscribedEllipsoidOptimizationProblem_feasibleSet_iff_subset_innerLePolyhedron
    a b v H τ ((mem_innerLePolyhedron_iff a b).mp hv)).mp hx
  obtain ⟨G,hG⟩ := sqrt_shape H
  have hi : MaximumVolumeInscribedEllipsoid.inscribedEllipsoid G v ⊆ innerLePolyhedron a b := by
    rw [MaximumVolumeInscribedEllipsoid.inscribedEllipsoid_eq_affineEllipsoid_sq, hG]
    exact he.2
  have hdp (A : 𝕊^n₊₊) : 0 < (toMatrix A).det := by
    rw [toMatrix_def]
    exact (strictPositiveSemidefiniteCone_posDef A).det_pos
  have hd : (toMatrix H).det ≤ M ^ 2 := by
    rw [← hG, det_mul, ← sq]
    exact pow_le_pow_left₀ (hdp G).le (hM G v hi) _
  rw [mem_circumscribedEllipsoidOptimizationProblem_feasibleSet_iff_formula] at hx
  exact (neg_le_neg (Real.log_le_log (hdp H) hd)).trans hx.1

abbrev CircumscribedEllipsoidPathFollowingScheme (ε : ℝ) :=
  Output cτ F 𝒟 (m + n + 1) ε P (ambientPointToFeasiblePoint a b v)

theorem exists_circumscribedEllipsoidPathFollowingScheme_of_strict
    (hstrict : Set.Nonempty 𝒟) (hoptimal : (P).optimalValue ≠ ⊥)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : CircumscribedEllipsoidPathFollowingScheme a b v ε,
      p.stopIndex ≤ ⌈16 * Real.sqrt (m + n + 1) *
        Real.log (max 1 (2 * (m + n + 1) / ε))⌉₊ ∧
      (ε ≤ (m + n : ℝ) / 2 → p.stopIndex ≤
        ⌈64 * Real.sqrt (m + n + 1) * Real.log ((m + n : ℝ) / ε)⌉₊) := by
  letI := barrier a b v
  letI := positive_hessian a b v
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension 𝒟 F)) :=
    ⟨closed_extension a b v⟩
  have hc : cτ ≠ 0 := by simp
  obtain ⟨p⟩ := output (ν := (m + n + 1)) P (ambientPointToFeasiblePoint a b v) hc hstrict
    (unitPenalty_bddBelow a b v hoptimal) (fun x => by rw [inner_cτ_eq_tau]; rfl)
    (fun y hy => ⟨_, (feasiblePointClosure a b v hstrict y hy).2,
      inner_cτ_feasiblePointClosure_eq_objective a b v hstrict y hy⟩) he
  have hA : 1 ≤ (m + n + 1 : ℝ) := by simp; positivity
  have hsize : (((m + n + 1) : NNReal) : ℝ) ≤ (m + n + 1 : ℝ) := by
    push_cast
    exact le_rfl
  refine ⟨p, p.certificate.bound hA hsize he, fun he' => ?_⟩
  apply p.stopIndex_le hA hsize _ he he'
  have hpos : 0 < (m + n : ℝ) := by linarith only [he, he']
  have hnat : 0 < m + n := by exact_mod_cast hpos
  have hmin : 1 ≤ (m + n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hnat)
  linarith only [hmin, Nat.cast_nonneg (α := ℝ) n]

/-- For a bounded polyhedron with nonzero normals and an interior center. -/
theorem exists_circumscribedEllipsoidPathFollowingScheme
    (hbounded : Bornology.IsBounded (innerLePolyhedron a b))
    (ha : ∀ i, a i ≠ 0) (hv : v ∈ interior (innerLePolyhedron a b))
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : CircumscribedEllipsoidPathFollowingScheme a b v ε,
      p.stopIndex ≤ ⌈16 * Real.sqrt (m + n + 1) *
        Real.log (max 1 (2 * (m + n + 1) / ε))⌉₊ ∧
      (ε ≤ (m + n : ℝ) / 2 → p.stopIndex ≤
        ⌈64 * Real.sqrt (m + n + 1) * Real.log ((m + n : ℝ) / ε)⌉₊) := by
  exact exists_circumscribedEllipsoidPathFollowingScheme_of_strict
    a b v (strictly_feasible a b v ha hv) (finite_value a b v hbounded (interior_subset hv)) he

end FixedCenterEllipsoid

end
