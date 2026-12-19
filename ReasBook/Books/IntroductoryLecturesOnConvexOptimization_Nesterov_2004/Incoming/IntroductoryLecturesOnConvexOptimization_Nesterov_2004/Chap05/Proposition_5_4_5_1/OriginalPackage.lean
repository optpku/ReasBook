/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_4_5_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.RawLower

/-!
# Fixed-center ellipsoids and the old stopping certificate

The old unshifted scheme cannot start on this epigraph. We give both
the exact obstruction and a separate, nonvacuous transfer from a finite
lower bound. The returned record uses the actual stop from the path
initialized at unit penalty. A zero-dimensional shape admits a direct
optimum with no iterations.
-/

noncomputable section

namespace FixedCenterEllipsoid.Original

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

def barrierPathFollowingOptimalValue {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (c : X) (D : Set X) : ℝ :=
  sInf ((fun y => inner ℝ c y) '' closure D)

theorem no_initialization (hstrict : Set.Nonempty 𝒟) {ν : NNReal}
    [IsSelfConcordantBarrierOnWith 𝒟 ν F] {β γ ε : ℝ} {x0 : 𝒟}
    (scheme : BarrierPathFollowingScheme cτ F ν x0 β γ ε) : False := by
  obtain ⟨l, hl⟩ := scheme.bddBelow_unshifted
  obtain ⟨⟨G,t⟩, hg, _, hs⟩ := hstrict
  let u := logDetBarrierAmbient n G - ∑ i : Fin m, Real.log ((b i - ⟪a i, v⟫)^2 - ⟪(G : Mat).toEuclideanLin (a i), a i⟫)
  let s := logDetBarrierAmbient n G + Real.exp (u - l + 1)
  have hm : (G, s) ∈ 𝒟 := by
    refine ⟨hg, ?_, hs⟩
    change 0 < s - logDetBarrierAmbient n G
    simpa only [s, add_sub_cancel_left] using Real.exp_pos (u-l+1)
  have h : l ≤ F (G, s) := hl ⟨_, hm, rfl⟩
  rw [circumscribedEllipsoidBarrierAmbient_apply] at h
  simp only [s, add_sub_cancel_left, Real.log_exp] at h
  unfold u at h
  linarith

theorem transfer (hstrict : Set.Nonempty 𝒟)
    (hfinite : BddBelow ((fun y => inner ℝ cτ y) '' closure 𝒟))
    (x : 𝒟) {ε : ℝ}
    (hgap : inner ℝ cτ (x : SymmMat × ℝ) - barrierPathFollowingOptimalValue cτ 𝒟 ≤ ε) :
    (P).IsApproximateMinimizer ε (ambientPointToFeasiblePoint a b v x) := by
  apply approximate_of_compare
  intro y hy
  have h : barrierPathFollowingOptimalValue cτ 𝒟 ≤ P y := by
    rw [← inner_cτ_feasiblePointClosure_eq_objective a b v hstrict y hy]
    exact csInf_le hfinite ⟨_, (feasiblePointClosure a b v hstrict y hy).2, rfl⟩
  have he : P (ambientPointToFeasiblePoint a b v x) = inner ℝ cτ (x : SymmMat × ℝ) := by
    rw [inner_cτ_eq_tau]
    rfl
  rw [he]
  linarith

theorem instantiateCircumscribedEllipsoidPathFollowingPackage
    (hstrict : Set.Nonempty 𝒟)
    (_hmn_pos : 0 < (m + n : ℝ))
    {ν : NNReal}
    [IsSelfConcordantBarrierOnWith 𝒟 ν F]
    {β γ ε : ℝ}
    {C : NNRealˣ}
    {x0 : 𝒟}
    {scheme : BarrierPathFollowingScheme cτ F ν x0 β γ ε}
    (_hβ : β < 1 / 2)
    (_hγ : 0 < γ)
    (hbound :
      scheme.stopIndex ≤
        ⌈((C : NNReal) : ℝ) * Real.sqrt (m + n + 1 : ℝ) *
          Real.log ((m + n : ℝ) / ε)⌉₊)
    (hgap :
      inner ℝ cτ (scheme scheme.stopIndex) - barrierPathFollowingOptimalValue cτ 𝒟 ≤ ε) :
    ∃ _hstopApprox :
        (P).IsApproximateMinimizer ε
          (ambientPointToFeasiblePoint a b v
            ⟨scheme scheme.stopIndex, scheme.mem_domain scheme.stopIndex⟩),
      scheme.stopIndex ≤
        ⌈((C : NNReal) : ℝ) * Real.sqrt (m + n + 1 : ℝ) *
          Real.log ((m + n : ℝ) / ε)⌉₊ := by
  by_cases hf : BddBelow ((fun y => inner ℝ cτ y) '' closure 𝒟)
  · exact ⟨transfer a b v hstrict hf
      ⟨scheme scheme.stopIndex, scheme.mem_domain scheme.stopIndex⟩ hgap, hbound⟩
  exact (no_initialization a b v hstrict scheme).elim

structure CircumscribedEllipsoidPathFollowingScheme
    (ε : ℝ)
    (C : NNRealˣ) where
  /-- The feasible point of `P` returned by the path-following method. -/
  stopPoint : (P).feasibleSet
  /-- The returned feasible point is `ε`-accurate for the owner optimization problem `P`. -/
  stopApprox :
    (P).IsApproximateMinimizer ε stopPoint
  /-- The number of path-following iterations used to produce `stopPoint`. -/
  stopIndex : ℕ
  /-- The stopping index satisfies the displayed
  `O(√(m + n + 1) log ((m + n) / ε))` bound. -/
  stopIndex_le :
    stopIndex ≤
      ⌈((C : NNReal) : ℝ) * Real.sqrt (m + n + 1 : ℝ) *
        Real.log ((m + n : ℝ) / ε)⌉₊

private def C : NNRealˣ := Units.mk0 (64:NNReal) (by norm_num)

private theorem zero_shape (a : Fin m → EuclideanSpace ℝ (Fin 0))
    (v : EuclideanSpace ℝ (Fin 0)) (hs : (circumscribedEllipsoidBarrierAmbientDomain a b v).Nonempty)
    {ε : ℝ} (he : 0 < ε) :
    Nonempty (CircumscribedEllipsoidPathFollowingScheme a b v ε C) := by
  obtain ⟨⟨H,t⟩, h⟩ := hs
  let point := ambientPointToFeasiblePoint a b v ⟨(H,t),h⟩
  let G := point.val.1
  have hm : (G, (0:ℝ)) ∈ (circumscribedEllipsoidOptimizationProblem a b v).feasibleSet := by
    rw [mem_circumscribedEllipsoidOptimizationProblem_feasibleSet_iff_formula]
    exact ⟨by simp, ((mem_circumscribedEllipsoidOptimizationProblem_feasibleSet_iff_formula
      a b v G t).mp point.2).2⟩
  refine ⟨⟨⟨_,hm⟩, approximate_of_compare ⟨_,hm⟩ ?_, 0, Nat.zero_le _⟩⟩
  rintro ⟨Y,u⟩ hy
  have hu := ((mem_circumscribedEllipsoidOptimizationProblem_feasibleSet_iff_formula
    a b v Y u).mp hy).1
  simp only [det_fin_zero, Real.log_one, neg_zero] at hu
  change (0:ℝ) ≤ u + ε
  linarith

private theorem free_shape (a : Fin 0 → EuclideanSpace ℝ (Fin 1))
    (b : Fin 0 → ℝ) (v : EuclideanSpace ℝ (Fin 1))
    (hopt : (circumscribedEllipsoidOptimizationProblem a b v).optimalValue ≠ ⊥) : False := by
  let w := (circumscribedEllipsoidOptimizationProblem a b v).optimalValue.toReal
  let r := Real.exp (1 - w)
  let G : 𝕊^1₊₊ := ⟨_, small_identity r (Real.exp_pos _)⟩
  have hd : (toMatrix G).det = r := by
    rw [toMatrix_def]
    change (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = _
    simp
  have hm : (G, w-1) ∈ (circumscribedEllipsoidOptimizationProblem a b v).feasibleSet := by
    rw [mem_circumscribedEllipsoidOptimizationProblem_feasibleSet_iff_formula, hd]
    exact ⟨by rw [show Real.log r = 1 - w from Real.log_exp _]; linarith, fun i => Fin.elim0 i⟩
  have hu : w ≤ w-1 := lower_of_feasible hopt hm
  linarith

theorem existsAmbientShortStepPackageOfOptimalValueGap
    {ν : NNReal}
    [IsSelfConcordantBarrierOnWith 𝒟 ν F]
    (hmn_pos : 0 < (m + n : ℝ))
    (hstrict : Set.Nonempty 𝒟)
    (hoptimal : (P).optimalValue ≠ ⊥)
    (_hν : ν ≤ (m + n + 1 : NNReal)) :
    ∃ C : NNRealˣ,
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        Nonempty (CircumscribedEllipsoidPathFollowingScheme (m := m) (n := n) a b v ε C) := by
  refine ⟨C, ?_⟩
  intro ε he he'
  by_cases hlarge : 2 ≤ m + n
  · obtain ⟨x,_,hb⟩ := exists_circumscribedEllipsoidPathFollowingScheme_of_strict
      a b v hstrict hoptimal he
    have hm : 2 ≤ (m+n:ℝ) := by exact_mod_cast hlarge
    refine ⟨⟨x.stopPoint, x.approximate, x.stopIndex, ?_⟩⟩
    have hc : ((C : NNReal) : ℝ) = 64 := by norm_num [C]
    rw [hc]
    exact hb (by linarith)
  have hm : 0 < m + n := by exact_mod_cast hmn_pos
  by_cases hn : n = 0
  · subst n
    exact zero_shape b a v hstrict he
  have hi : m = 0 := by omega
  have hj : n = 1 := by omega
  subst m n
  exact (free_shape a b v hoptimal).elim

theorem exists_circumscribedEllipsoidPathFollowingScheme
    {ν : NNReal} [IsSelfConcordantBarrierOnWith 𝒟 ν F]
    (hmn_pos : 0 < (m + n : ℝ)) (hstrict : Set.Nonempty 𝒟)
    (hoptimal : (P).optimalValue ≠ ⊥) (hν : ν ≤ (m + n + 1 : NNReal)) :
    ∃ C : NNRealˣ, ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      Nonempty (CircumscribedEllipsoidPathFollowingScheme a b v ε C) :=
  existsAmbientShortStepPackageOfOptimalValueGap a b v hmn_pos hstrict hoptimal hν

end FixedCenterEllipsoid.Original
