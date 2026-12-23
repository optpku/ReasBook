/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_5_1.Feasibility
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.UnitOutput

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_5_1.Geometry

/-!
# Enclosing finitely many points by a minimum volume ellipsoid (5.4.17)

Use the center of the unit penalty problem for initialization. The returned
point is the projection of the actual stopping iterate. The count below
measures the subsequent short steps.
-/

noncomputable section

namespace MinimumVolumeEnclosingEllipsoid

open EllipsoidBarrier Matrix StrictPositiveSemidefiniteCone UnitPenaltyPath BarrierPathFollowingScheme
open scoped BigOperators Gradient RealInnerProductSpace RealSymmetricMatrixSpace

variable {ι : Type*} [Fintype ι] {n : ℕ}
  (a : ι → EuclideanSpace ℝ (Fin n))

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "SymmMat" => 𝕊^n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "𝒟" => minimumVolumeEnclosingEllipsoidBarrierAmbientDomain a
local notation "F" => minimumVolumeEnclosingEllipsoidBarrierAmbient a
local notation "P" => minimumVolumeEnclosingEllipsoidProblem a
local notation "cτ" => ((0 : SymmMat), (0 : E), (1 : ℝ))

local notation "Ambient" => SymmMat × E × ℝ

theorem barrier : IsSelfConcordantBarrierOnWith 𝒟 (Fintype.card ι + n + 1) F := by
  let shape : Ambient →ₗ[ℝ] SymmMat := (LinearMap.fst ℝ SymmMat (E × ℝ))
  let time : Ambient →ₗ[ℝ] ℝ := ((LinearMap.snd ℝ E ℝ).comp (LinearMap.snd ℝ SymmMat (E × ℝ)))
  let center : Ambient →ₗ[ℝ] E := ((LinearMap.fst ℝ E ℝ).comp (LinearMap.snd ℝ SymmMat (E × ℝ)))
  let A (i : ι) : Ambient →ₗ[ℝ] E := ((atPoint (a i)).comp shape) - center
  have hs := add_family (κ := 1) (determinant shape time)
    (fun i => {x | 0 < 1 - ‖A i x‖ ^ 2})
    (fun i x => -Real.log (1 - ‖A i x‖ ^ 2))
    (fun i => ball_slack (A i))
  convert! hs using 1
  · ext ⟨H, w, τ⟩
    rw [mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff]
    simp only [Set.mem_setOf_eq, and_assoc]
    <;> rfl
  · ring
  · funext ⟨H, w, τ⟩
    rw [minimumVolumeEnclosingEllipsoidBarrierAmbient_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rfl

theorem closed_extension : ClosedConvexFunction (fenchelPrimalExtension 𝒟 F) := by
  let shape : Ambient →ₗ[ℝ] SymmMat := (LinearMap.fst ℝ SymmMat (E × ℝ))
  let time : Ambient →ₗ[ℝ] ℝ := ((LinearMap.snd ℝ E ℝ).comp (LinearMap.snd ℝ SymmMat (E × ℝ)))
  let center : Ambient →ₗ[ℝ] E := ((LinearMap.fst ℝ E ℝ).comp (LinearMap.snd ℝ SymmMat (E × ℝ)))
  let A (i : ι) : Ambient →ₗ[ℝ] E := ((atPoint (a i)).comp shape) - center
  apply EllipsoidBarrier.closed (barrier a) shape time (fun i x => 1 - ‖A i x‖ ^ 2)
  · intro i
    exact continuous_const.sub ((A i).continuous_of_finiteDimensional.norm.pow 2)
  · rintro ⟨H, w, τ⟩ hx
    rw [mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff] at hx
    exact hx
  · rintro ⟨H, w, τ⟩ _
    rw [minimumVolumeEnclosingEllipsoidBarrierAmbient_apply]
    rfl
  · rintro ⟨H, w, τ⟩ hx hH hτ hi
    rw [mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff]
    exact ⟨hH,hτ,hi⟩

theorem positive_hessian [Nonempty ι] :
    HasPositiveDefiniteHessianOn 𝒟 F := by
  apply IsSelfConcordantOn.hasPositiveDefiniteHessianOn_of_no_affine_line
    ⟨1, (barrier a).toIsStandardSelfConcordantOn⟩
    (closedConvexFunction_fenchelPrimalExtension_iff.mp (closed_extension a)).1
  rintro ⟨H, w, τ⟩ ⟨K, z, δ⟩ hne h
  have hm (t : ℝ) := (mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff a
    (H + t • K) (w + t • z) (τ + t * δ)).mp (h t)
  obtain ⟨hK,hδ⟩ := epigraph_zero (fun t => ⟨(hm t).1, (hm t).2.1⟩)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hz : z = 0 := by
    apply bounded_zero (v := w) (b := ‖(H : Mat).toEuclideanLin (a i)‖ + 1)
    intro t
    have hs := (hm t).2.2 i
    rw [hK, smul_zero, add_zero] at hs
    have hn : ‖(H : Mat).toEuclideanLin (a i) - (w + t • z)‖ ≤ 1 := by
      nlinarith
    have ht := norm_sub_le ((H : Mat).toEuclideanLin (a i))
      ((H : Mat).toEuclideanLin (a i) - (w + t • z))
    rw [sub_sub_cancel] at ht
    exact ht.trans (add_le_add le_rfl hn)
  exact hne (by simp [hK, hδ, hz])

/-- The ball slacks are at most one. A finite lower bound on the
epigraph objective therefore also bounds the unit penalty from below. -/
theorem unitPenalty_bddBelow (hoptimal : (P).optimalValue ≠ ⊥) :
    BddBelow (centralPathPenaltyObjective cτ F 1 '' 𝒟) := by
  refine ⟨2 * (P).optimalValue.toReal + 1, ?_⟩
  rintro _ ⟨⟨H, v, τ⟩, hx, rfl⟩
  obtain ⟨hH, hτ, hs⟩ :=
    (mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff a H v τ).mp hx
  let G : 𝕊^n₊₊ := ⟨H, hH⟩
  have hfeas : (G, v, τ) ∈ (P).feasibleSet :=
    (ambientPointToFeasiblePoint a ⟨(H, v, τ), hx⟩).2
  have hlow : (P).optimalValue.toReal ≤ logDetBarrierAmbient n H := by
    apply lower_of_feasible (x := (G, v, logDetBarrierAmbient n H)) hoptimal
    rw [mem_minimumVolumeEnclosingEllipsoidProblem_feasibleSet_iff_formula] at hfeas ⊢
    exact ⟨by simp [G, toMatrix_def, logDetBarrierAmbient_apply], hfeas.2⟩
  have hslog : ∑ i, Real.log (1 - ‖(H : Mat).toEuclideanLin (a i) - v‖ ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Real.log_nonpos (hs i).le (sub_le_self _ (sq_nonneg _))
  rw [centralPathPenaltyObjective_apply, one_mul, inner_cτ_eq_tau,
    minimumVolumeEnclosingEllipsoidBarrierAmbient_apply]
  dsimp only
  linarith only [unit_lower (R := 0) hτ hlow, hslog]

theorem strictly_feasible : Set.Nonempty 𝒟 := by
  obtain ⟨R,hR⟩ := (Set.finite_range a).isBounded.exists_norm_le
  let r := 1 / (|R| + 1)
  have hr : 0 < r := by unfold r; positivity
  let H := r • (1 : SymmMat)
  refine ⟨(H,0,1 + logDetBarrierAmbient n H),?_⟩
  rw [mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff]
  refine ⟨small_identity r hr,by linarith, fun i => ?_⟩
  have hlt : r * ‖a i‖ < 1 := by
    rw [show r = 1 / (|R| + 1) from rfl, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [hR (a i) ⟨i,rfl⟩, le_abs_self R]
  unfold H
  rw [identity_action, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hh := mul_nonneg hr.le (norm_nonneg (a i))
  nlinarith

theorem finite_value (hull : (interior (convexHull ℝ (Set.range a))).Nonempty) :
    (P).optimalValue ≠ ⊥ := by
  obtain ⟨M,hM⟩ := enclosing_bound a hull
  apply finite_infimum P (-Real.log M)
  rintro ⟨H,v,τ⟩ hx
  rw [mem_minimumVolumeEnclosingEllipsoidProblem_feasibleSet_iff_formula] at hx
  have hd : 0 < (toMatrix H).det := by
    rw [toMatrix_def]
    exact (strictPositiveSemidefiniteCone_posDef H).det_pos
  exact (neg_le_neg (Real.log_le_log hd (hM _ _ hx.2))).trans hx.1

abbrev MinimumVolumeEnclosingEllipsoidPathFollowingScheme (ε : ℝ) :=
  Output cτ F 𝒟 (Fintype.card ι + n + 1) ε P (ambientPointToFeasiblePoint a)

theorem exists_minimumVolumeEnclosingEllipsoidPathFollowingScheme_of_strict
    [Nonempty ι]
    (hstrict : Set.Nonempty 𝒟) (hoptimal : (P).optimalValue ≠ ⊥)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : MinimumVolumeEnclosingEllipsoidPathFollowingScheme a ε,
      p.stopIndex ≤ ⌈16 * Real.sqrt (Fintype.card ι + n + 1) *
        Real.log (max 1 (2 * (Fintype.card ι + n + 1) / ε))⌉₊ ∧
      (ε ≤ (Fintype.card ι + n : ℝ) / 2 → p.stopIndex ≤
        ⌈64 * Real.sqrt (Fintype.card ι + n + 1) * Real.log ((Fintype.card ι + n : ℝ) / ε)⌉₊) := by
  letI := barrier a
  letI := positive_hessian a
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension 𝒟 F)) :=
    ⟨closed_extension a⟩
  have hc : cτ ≠ 0 := by simp
  obtain ⟨p⟩ := output (ν := (Fintype.card ι + n + 1)) P (ambientPointToFeasiblePoint a) hc hstrict
    (unitPenalty_bddBelow a hoptimal) (fun x => by rw [inner_cτ_eq_tau]; rfl)
    (fun y hy => ⟨_, (feasiblePointClosurePoint a y hy).2,
      inner_cτ_feasiblePointClosure_eq_objective a y hy⟩) he
  have hA : 1 ≤ (Fintype.card ι + n + 1 : ℝ) := by simp; positivity
  have hsize : (((Fintype.card ι + n + 1) : NNReal) : ℝ) ≤ (Fintype.card ι + n + 1 : ℝ) := by
    push_cast
    exact le_rfl
  refine ⟨p, p.certificate.bound hA hsize he, fun he' => ?_⟩
  apply p.stopIndex_le hA hsize _ he he'
  have hpos : 0 < (Fintype.card ι + n : ℝ) := by linarith only [he, he']
  have hnat : 0 < Fintype.card ι + n := by exact_mod_cast hpos
  have hmin : 1 ≤ (Fintype.card ι + n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hnat)
  linarith only [hmin, Nat.cast_nonneg (α := ℝ) n]

/-- A nonempty finite family whose convex hull contains a ball has a finite optimal value. -/
theorem exists_minimumVolumeEnclosingEllipsoidPathFollowingScheme
    [Nonempty ι]
    (hull : (interior (convexHull ℝ (Set.range a))).Nonempty)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : MinimumVolumeEnclosingEllipsoidPathFollowingScheme a ε,
      p.stopIndex ≤ ⌈16 * Real.sqrt (Fintype.card ι + n + 1) *
        Real.log (max 1 (2 * (Fintype.card ι + n + 1) / ε))⌉₊ ∧
      (ε ≤ (Fintype.card ι + n : ℝ) / 2 → p.stopIndex ≤
        ⌈64 * Real.sqrt (Fintype.card ι + n + 1) * Real.log ((Fintype.card ι + n : ℝ) / ε)⌉₊) := by
  exact exists_minimumVolumeEnclosingEllipsoidPathFollowingScheme_of_strict
    a (strictly_feasible a) (finite_value a hull) he

end MinimumVolumeEnclosingEllipsoid

end
