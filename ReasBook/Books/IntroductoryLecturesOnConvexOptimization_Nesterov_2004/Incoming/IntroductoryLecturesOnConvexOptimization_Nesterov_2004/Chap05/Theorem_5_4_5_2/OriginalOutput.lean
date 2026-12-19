/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_5_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.RawLower

/-!
# The two original initializations in the free-center problem

A nonempty epigraph with a finite optimal value need not have a center for
the unshifted barrier. Independently, an unconstrained shape makes the
objective unbounded below despite strict feasibility.
-/

noncomputable section

namespace MaximumVolumeInscribedEllipsoid.Original

open EllipsoidBarrier Matrix StrictPositiveSemidefiniteCone BarrierPathFollowingScheme
open scoped BigOperators Gradient RealInnerProductSpace RealSymmetricMatrixSpace

variable {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "SymmMat" => 𝕊^n
local notation "𝒟" => logarithmicBarrierAmbientDomain a b
local notation "F" => logarithmicBarrierAmbient a b
local notation "P" => optimizationProblem a b
local notation "cτ" => ((0 : SymmMat), (0 : E), (1 : ℝ))

theorem logarithmicBarrierAmbient.instIsSelfConcordantBarrierOnWith :
    IsSelfConcordantBarrierOnWith 𝒟 (2 * m + n + 1) F := barrier a b

attribute [local instance] logarithmicBarrierAmbient.instIsSelfConcordantBarrierOnWith

theorem no_initialization (hstrict : Set.Nonempty 𝒟)
    {β γ ε : ℝ} {x0 : 𝒟}
    (scheme : BarrierPathFollowingScheme cτ F (2 * m + n + 1) x0 β γ ε) : False := by
  obtain ⟨l, hl⟩ := scheme.bddBelow_unshifted
  obtain ⟨⟨G,w,t⟩, hg, _, hs⟩ := hstrict
  let u := logDetBarrierAmbient n G +
    ∑ i : Fin m, secondOrderConeBarrier ((G : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (a i), b i - inner ℝ (a i) w)
  let s := logDetBarrierAmbient n G + Real.exp (u - l + 1)
  have hm : (G,w,s) ∈ 𝒟 := by
    refine ⟨hg, ?_, hs⟩
    change 0 < s - logDetBarrierAmbient n G
    simpa only [s, add_sub_cancel_left] using Real.exp_pos (u-l+1)
  have h : l ≤ F (G,w,s) := hl ⟨_, hm, rfl⟩
  rw [logarithmicBarrierAmbient_apply] at h
  simp only [s, add_sub_cancel_left, Real.log_exp] at h
  unfold u at h
  linarith

structure MaximumVolumeInscribedEllipsoidPathFollowingScheme
    (ε : ℝ)
    (C : NNRealˣ) where
  stopPoint : (P).feasibleSet
  optimality_gap :
    ∀ y ∈ (P).feasibleSet,
      P stopPoint ≤ P y + ε
  stopIndex : ℕ
  stopIndex_le :
    stopIndex ≤
      ⌈((C : NNReal) : ℝ) * Real.sqrt (2 * m + n + 1 : ℝ) *
        Real.log ((m + n : ℝ) / ε)⌉₊

structure AmbientShortStepScheme
    [IsSelfConcordantBarrierOnWith 𝒟 (2 * m + n + 1) F]
    (ε : ℝ) (C : NNRealˣ) where
  β : ℝ
  γ : ℝ
  x0 : 𝒟
  scheme : BarrierPathFollowingScheme cτ F (2 * m + n + 1) x0 β γ ε
  optimality_gap :
    ∀ y ∈ (P).feasibleSet,
      P (ambientPointToFeasiblePoint a b ⟨scheme scheme.stopIndex, scheme.mem_domain scheme.stopIndex⟩) ≤ P y + ε
  stopIndex_le :
    scheme.stopIndex ≤
      ⌈((C : NNReal) : ℝ) * Real.sqrt (2 * m + n + 1 : ℝ) *
        Real.log ((m + n : ℝ) / ε)⌉₊

/-- No zero-parameter start exists, even when the objective is bounded
below. A dimension-zero shape with one strict slack witnesses the hypotheses. -/
theorem not_existsAmbientShortStepSchemeOfOptimalValueGap :
    ¬ ∀ {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
    (logarithmicBarrierAmbientDomain a b).Nonempty →
    BddBelow ((optimizationProblem a b) '' (optimizationProblem a b).feasibleSet) →
    0 < (m + n : ℝ) →
    ∃ C : NNRealˣ, ∀ {ε : ℝ}, 0 < ε → ε < (m + n : ℝ) →
      Nonempty (AmbientShortStepScheme a b ε C) := by
  intro h
  let a₀ : Fin 1 → EuclideanSpace ℝ (Fin 0) := fun _ => 0
  let b₀ : Fin 1 → ℝ := fun _ => 1
  have hs : (logarithmicBarrierAmbientDomain a₀ b₀).Nonempty := by
    refine ⟨((1:ℝ) • (1 : 𝕊^0), 0, 1), ?_⟩
    rw [mem_logarithmicBarrierAmbientDomain_iff]
    exact ⟨small_identity _ one_pos, by simp [logDetBarrierAmbient_apply],
      fun i => by simp [a₀,b₀]⟩
  have hb : BddBelow ((optimizationProblem a₀ b₀) '' (optimizationProblem a₀ b₀).feasibleSet) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨G,w,t⟩,hy,rfl⟩
    have ht := ((mem_feasibleSet_iff_formula a₀ b₀ G w t).mp hy).1
    change (0:ℝ) ≤ t
    simpa only [det_fin_zero, Real.log_one, neg_zero] using ht
  obtain ⟨C,hC⟩ := h a₀ b₀ hs hb (by norm_num)
  obtain ⟨s⟩ := hC (ε := 1/2) (by norm_num) (by norm_num)
  exact no_initialization a₀ b₀ hs s.scheme

/-- Every strictly feasible ambient point gives an interior feasible
point for the optimization problem on triples. -/
theorem interior_nonempty (hs : Set.Nonempty 𝒟) :
    (interior (P).feasibleSet).Nonempty := by
  let lift : 𝕊^n₊₊ × E × ℝ → SymmMat × E × ℝ := fun z => (z.1.val,z.2)
  have hc : Continuous lift := by unfold lift; fun_prop
  have ho := (barrier a b).toIsStandardSelfConcordantOn.isOpen_domain.preimage hc
  have hsub : lift ⁻¹' 𝒟 ⊆ (P).feasibleSet := by
    rintro ⟨G,w,t⟩ hx
    exact (ambientPointToFeasiblePoint a b ⟨_,hx⟩).2
  obtain ⟨x,hx⟩ := hs
  exact ⟨(ambientPointToFeasiblePoint a b ⟨x,hx⟩).1, interior_maximal hsub ho hx⟩

/-- With no supporting halfspaces the shape can grow without bound.
An interior epigraph point alone gives no approximate minimizer. -/
theorem not_exists_maximumVolumeInscribedEllipsoidPathFollowingScheme :
    ¬ ∀ {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
      (interior (optimizationProblem a b).feasibleSet).Nonempty →
      ∃ C : NNRealˣ, ∀ {ε : ℝ}, 0 < ε →
        Nonempty (MaximumVolumeInscribedEllipsoidPathFollowingScheme a b ε C) := by
  intro h
  let a₀ : Fin 0 → EuclideanSpace ℝ (Fin 1) := fun _ => 0
  let b₀ : Fin 0 → ℝ := fun _ => 0
  have hs : (logarithmicBarrierAmbientDomain a₀ b₀).Nonempty := by
    let H := (1:ℝ) • (1 : 𝕊^1)
    refine ⟨(H, 0, 1 + logDetBarrierAmbient 1 H), ?_⟩
    rw [mem_logarithmicBarrierAmbientDomain_iff]
    exact ⟨small_identity _ one_pos, by linarith, fun i => Fin.elim0 i⟩
  obtain ⟨C, hC⟩ := h a₀ b₀ (interior_nonempty _ _ hs)
  obtain ⟨s⟩ := hC (ε := 1) one_pos
  let w := (optimizationProblem a₀ b₀) s.stopPoint
  let r := Real.exp (2 - w)
  let G : 𝕊^1₊₊ := ⟨_, small_identity r (Real.exp_pos _)⟩
  have hd : (toMatrix G).det = r := by
    rw [toMatrix_def]
    change (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = _
    simp
  have hm : (G, 0, w-2) ∈ (optimizationProblem a₀ b₀).feasibleSet := by
    apply (mem_feasibleSet_iff_formula _ _ G 0 (w-2)).mpr
    rw [hd, show Real.log r = 2 - w from Real.log_exp _]
    exact ⟨by linarith, fun i => Fin.elim0 i⟩
  have hu : w ≤ (w-2)+1 := s.optimality_gap _ hm
  linarith

end MaximumVolumeInscribedEllipsoid.Original
