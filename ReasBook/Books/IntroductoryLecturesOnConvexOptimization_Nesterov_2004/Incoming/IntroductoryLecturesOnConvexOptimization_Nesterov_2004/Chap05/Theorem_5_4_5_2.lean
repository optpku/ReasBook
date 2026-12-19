/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_5_2.Feasibility
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.UnitOutput

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_5_1.Geometry

/-!
# Maximum volume inscribed ellipsoid in a bounded polyhedron (5.4.19)

Use the center of the unit penalty problem for initialization. The returned
point is the projection of the actual stopping iterate. The count below
measures the subsequent short steps.
-/

noncomputable section

namespace MaximumVolumeInscribedEllipsoid

open EllipsoidBarrier Matrix StrictPositiveSemidefiniteCone UnitPenaltyPath BarrierPathFollowingScheme
open scoped BigOperators Gradient RealInnerProductSpace RealSymmetricMatrixSpace

variable {m n : ℕ}
  (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "SymmMat" => 𝕊^n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "𝒟" => logarithmicBarrierAmbientDomain a b
local notation "F" => logarithmicBarrierAmbient a b
local notation "P" => optimizationProblem a b
local notation "cτ" => ((0 : SymmMat), (0 : E), (1 : ℝ))

local notation "Ambient" => SymmMat × E × ℝ

theorem barrier : IsSelfConcordantBarrierOnWith 𝒟 (2 * m + n + 1) F := by
  let shape : Ambient →ₗ[ℝ] SymmMat := (LinearMap.fst ℝ SymmMat (E × ℝ))
  let time : Ambient →ₗ[ℝ] ℝ := ((LinearMap.snd ℝ E ℝ).comp (LinearMap.snd ℝ SymmMat (E × ℝ)))
  let center : Ambient →ₗ[ℝ] E := ((LinearMap.fst ℝ E ℝ).comp (LinearMap.snd ℝ SymmMat (E × ℝ)))
  let A (i : Fin m) : Ambient →ₗ[ℝ] E := ((atPoint (a i)).comp shape)
  let r (i : Fin m) := b i
  let L (i : Fin m) : Ambient →ₗ[ℝ] ℝ := (innerₗ E (a i)).comp center
  have hs := add_family (κ := 2) (determinant shape time)
    (fun i => {x | ‖A i x‖ < r i - L i x})
    (fun i x => secondOrderConeBarrier (A i x, r i - L i x))
    (fun i => cone_slack (r i) (L i) (A i))
  convert! hs using 1
  · ext ⟨H, w, τ⟩
    rw [mem_logarithmicBarrierAmbientDomain_iff]
    simp only [Set.mem_setOf_eq, and_assoc]
    <;> rfl
  · rw [Fintype.card_fin]; ring

theorem closed_extension : ClosedConvexFunction (fenchelPrimalExtension 𝒟 F) := by
  let shape : Ambient →ₗ[ℝ] SymmMat := (LinearMap.fst ℝ SymmMat (E × ℝ))
  let time : Ambient →ₗ[ℝ] ℝ := ((LinearMap.snd ℝ E ℝ).comp (LinearMap.snd ℝ SymmMat (E × ℝ)))
  let center : Ambient →ₗ[ℝ] E := ((LinearMap.fst ℝ E ℝ).comp (LinearMap.snd ℝ SymmMat (E × ℝ)))
  let A (i : Fin m) : Ambient →ₗ[ℝ] E := ((atPoint (a i)).comp shape)
  let r (i : Fin m) := b i
  let L (i : Fin m) : Ambient →ₗ[ℝ] ℝ := (innerₗ E (a i)).comp center
  apply EllipsoidBarrier.closed (barrier a b) shape time (fun i x => (r i - L i x) ^ 2 - ‖A i x‖ ^ 2)
  · intro i
    exact ((continuous_const.sub (L i).continuous_of_finiteDimensional).pow 2).sub
      ((A i).continuous_of_finiteDimensional.norm.pow 2)
  · rintro ⟨H, w, τ⟩ hx
    rw [mem_logarithmicBarrierAmbientDomain_iff] at hx
    refine ⟨hx.1, hx.2.1, fun i => sub_pos.mpr ?_⟩
    exact pow_lt_pow_left₀ (hx.2.2 i) (norm_nonneg _) (by decide)
  · rintro ⟨H, w, τ⟩ _
    rw [logarithmicBarrierAmbient_apply]
    simp only [secondOrderConeBarrier_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rfl
  · rintro ⟨H, w, τ⟩ hx hH hτ hi
    rw [mem_logarithmicBarrierAmbientDomain_iff]
    refine ⟨hH,hτ,fun i => ?_⟩
    have hn : 0 ≤ r i - L i (H,w,τ) := by
      refine nonneg_on_closure (g := fun x => r i - L i x)
        (continuous_const.sub (L i).continuous_of_finiteDimensional) ?_ hx
      rintro ⟨J, u, t⟩ hy
      rw [mem_logarithmicBarrierAmbientDomain_iff] at hy
      exact (norm_nonneg _).trans_lt (hy.2.2 i)
    exact (sq_lt_sq₀ (norm_nonneg _) hn).mp (sub_pos.mp (hi i))

theorem positive_hessian (hbounded : Bornology.IsBounded (innerLePolyhedron a b)) :
    HasPositiveDefiniteHessianOn 𝒟 F := by
  apply IsSelfConcordantOn.hasPositiveDefiniteHessianOn_of_no_affine_line
    ⟨1, (barrier a b).toIsStandardSelfConcordantOn⟩
    (closedConvexFunction_fenchelPrimalExtension_iff.mp (closed_extension a b)).1
  rintro ⟨H, w, τ⟩ ⟨K, z, δ⟩ hne h
  have hm (t : ℝ) := (mem_logarithmicBarrierAmbientDomain_iff a b
    (H + t • K) (w + t • z) (τ + t * δ)).mp (h t)
  obtain ⟨hK,hδ⟩ := epigraph_zero (fun t => ⟨(hm t).1, (hm t).2.1⟩)
  obtain ⟨R,hR⟩ := hbounded.exists_norm_le
  have hz : z = 0 := by
    refine bounded_zero (v := w) (b := R) (fun t => hR _ ?_)
    exact (mem_innerLePolyhedron_iff a b).mpr (fun i =>
      sub_nonneg.mp ((norm_nonneg _).trans ((hm t).2.2 i).le))
  exact hne (by simp [hK, hδ, hz])

/-- All admissible centers lie in the polytope. Each Lorentz slack
therefore admits an upper bound depending only on the input polytope. -/
theorem unitPenalty_bddBelow (hbounded : Bornology.IsBounded (innerLePolyhedron a b))
    (hoptimal : (P).optimalValue ≠ ⊥) :
    BddBelow (centralPathPenaltyObjective cτ F 1 '' 𝒟) := by
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  refine ⟨2 * (P).optimalValue.toReal + 1 +
    ∑ i, -Real.log ((b i + ‖a i‖ * R) ^ 2), ?_⟩
  rintro _ ⟨⟨H, v, τ⟩, hx, rfl⟩
  obtain ⟨hH, hτ, hs⟩ := (mem_logarithmicBarrierAmbientDomain_iff a b H v τ).mp hx
  let G : 𝕊^n₊₊ := ⟨H, hH⟩
  have hfeas : (G, v, τ) ∈ feasibleSet a b :=
    (ambientPointToFeasiblePoint a b ⟨(H, v, τ), hx⟩).2
  have hlow : (P).optimalValue.toReal ≤ logDetBarrierAmbient n H := by
    apply lower_of_feasible (x := (G, v, logDetBarrierAmbient n H)) hoptimal
    exact (mem_feasibleSet_iff a b G v _).mpr
      ⟨le_rfl, ((mem_feasibleSet_iff a b G v τ).mp hfeas).2⟩
  have hv : v ∈ innerLePolyhedron a b :=
    (mem_innerLePolyhedron_iff a b).mpr fun i =>
      sub_nonneg.mp ((norm_nonneg _).trans (hs i).le)
  have hslog : (∑ i, -Real.log ((b i + ‖a i‖ * R) ^ 2)) ≤
      ∑ i, secondOrderConeBarrier ((H : Mat).toEuclideanLin (a i), b i - ⟪a i, v⟫) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [secondOrderConeBarrier_apply]
    dsimp only
    have hp := (norm_nonneg _).trans_lt (hs i)
    have hu : b i - ⟪a i, v⟫ ≤ b i + ‖a i‖ * R := by
      rw [sub_eq_add_neg]
      exact add_le_add le_rfl ((neg_le_abs _).trans
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hR v hv) (norm_nonneg _))))
    exact neg_le_neg (Real.log_le_log
      (sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg ((H : Mat).toEuclideanLin (a i))])
        (hs i)))
      ((sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ hp.le hu 2)))
  rw [centralPathPenaltyObjective_apply, one_mul, inner_cτ_eq_tau, logarithmicBarrierAmbient_apply]
  dsimp only
  linarith only [unit_lower (R := 0) hτ hlow, hslog]

theorem strictly_feasible (ha : ∀ i, a i ≠ 0) (hQ : (interior (innerLePolyhedron a b)).Nonempty) :
    Set.Nonempty 𝒟 := by
  obtain ⟨v,hv⟩ := hQ
  obtain ⟨r,hr,hi⟩ := inside_ball a b v ha hv
  let H := r • (1 : SymmMat)
  refine ⟨(H,v,1 + logDetBarrierAmbient n H),?_⟩
  rw [mem_logarithmicBarrierAmbientDomain_iff]
  refine ⟨small_identity r hr,by linarith,fun i => ?_⟩
  unfold H
  rw [identity_action, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact hi i

theorem finite_value (hbounded : Bornology.IsBounded (innerLePolyhedron a b)) :
    (P).optimalValue ≠ ⊥ := by
  obtain ⟨M,hM⟩ := inscribed_bound hbounded
  apply finite_infimum P (-Real.log M)
  rintro ⟨G,v,τ⟩ hx
  have he := (mem_feasibleSet_iff a b G v τ).mp hx
  have hd : 0 < (toMatrix G).det := by
    rw [toMatrix_def]
    exact (strictPositiveSemidefiniteCone_posDef G).det_pos
  exact (neg_le_neg (Real.log_le_log hd (hM _ _ he.2))).trans
    ((mem_feasibleSet_iff_formula a b G v τ).mp hx).1

abbrev MaximumVolumeInscribedEllipsoidPathFollowingScheme (ε : ℝ) :=
  Output cτ F 𝒟 (2 * m + n + 1) ε P (ambientPointToFeasiblePoint a b)

theorem exists_maximumVolumeInscribedEllipsoidPathFollowingScheme_of_strict
    (hbounded : Bornology.IsBounded (innerLePolyhedron a b))
    (hstrict : Set.Nonempty 𝒟) (hoptimal : (P).optimalValue ≠ ⊥)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : MaximumVolumeInscribedEllipsoidPathFollowingScheme a b ε,
      p.stopIndex ≤ ⌈16 * Real.sqrt (2 * m + n + 1) *
        Real.log (max 1 (2 * (2 * m + n + 1) / ε))⌉₊ ∧
      (ε ≤ (m + n : ℝ) / 2 → p.stopIndex ≤
        ⌈64 * Real.sqrt (2 * m + n + 1) * Real.log ((m + n : ℝ) / ε)⌉₊) := by
  letI := barrier a b
  letI := positive_hessian a b hbounded
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension 𝒟 F)) :=
    ⟨closed_extension a b⟩
  have hc : cτ ≠ 0 := by simp
  obtain ⟨p⟩ := output (ν := (2 * m + n + 1)) P (ambientPointToFeasiblePoint a b) hc hstrict
    (unitPenalty_bddBelow a b hbounded hoptimal) (fun x => by rw [inner_cτ_eq_tau]; rfl)
    (fun y hy => ⟨_, (feasiblePointClosure a b hstrict y hy).2,
      inner_cτ_feasiblePointClosure_eq_objective a b hstrict y hy⟩) he
  have hA : 1 ≤ (2 * m + n + 1 : ℝ) := by simp; positivity
  have hsize : (((2 * m + n + 1) : NNReal) : ℝ) ≤ (2 * m + n + 1 : ℝ) := by
    push_cast
    exact le_rfl
  refine ⟨p, p.certificate.bound hA hsize he, fun he' => ?_⟩
  apply p.stopIndex_le hA hsize _ he he'
  have hpos : 0 < (m + n : ℝ) := by linarith only [he, he']
  have hnat : 0 < m + n := by exact_mod_cast hpos
  have hmin : 1 ≤ (m + n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hnat)
  linarith only [hmin, Nat.cast_nonneg (α := ℝ) n]

/-- For a bounded full-dimensional polyhedron given by nonzero normals. -/
theorem exists_maximumVolumeInscribedEllipsoidPathFollowingScheme
    (hbounded : Bornology.IsBounded (innerLePolyhedron a b))
    (ha : ∀ i, a i ≠ 0) (hQ : (interior (innerLePolyhedron a b)).Nonempty)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : MaximumVolumeInscribedEllipsoidPathFollowingScheme a b ε,
      p.stopIndex ≤ ⌈16 * Real.sqrt (2 * m + n + 1) *
        Real.log (max 1 (2 * (2 * m + n + 1) / ε))⌉₊ ∧
      (ε ≤ (m + n : ℝ) / 2 → p.stopIndex ≤
        ⌈64 * Real.sqrt (2 * m + n + 1) * Real.log ((m + n : ℝ) / ε)⌉₊) := by
  exact exists_maximumVolumeInscribedEllipsoidPathFollowingScheme_of_strict
    a b hbounded (strictly_feasible a b ha hQ) (finite_value a b hbounded) he

end MaximumVolumeInscribedEllipsoid

end
