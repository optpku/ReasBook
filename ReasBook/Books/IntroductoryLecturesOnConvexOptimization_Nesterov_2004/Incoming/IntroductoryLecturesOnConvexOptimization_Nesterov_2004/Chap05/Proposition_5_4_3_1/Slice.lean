/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_3_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_3_2.Barrier
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_3
import ReasLib.Analysis.Convex.BarrierClosure

/-! # Restricting the logarithmic barrier to the solution space of the equalities -/

noncomputable section

open scoped EuclideanOrthant
open Filter Topology

namespace LPBarrier

variable {m n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Eₘ" => EuclideanSpace ℝ (Fin m)

variable (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))

/-- Coordinates on an affine slice through the strictly feasible point `u`. -/
def lift : K →ᴬ[ℝ] Eₙ :=
  ContinuousAffineMap.const ℝ K u + K.subtypeL.toContinuousAffineMap

@[simp] theorem lift_apply (y : K) : lift K u y = u + (y : Eₙ) := rfl

def domain : Set K := lift K u ⁻¹' (ℝ₊₊^n : Set Eₙ)

def barrier : K → ℝ := standardLogarithmicBarrierAmbient n ∘ lift K u

@[simp] theorem mem_domain {y : K} :
    y ∈ domain K u ↔ ∀ i, 0 < u i + (y : Eₙ) i := Iff.rfl

instance self : IsSelfConcordantBarrierOnWith (domain K u) n (barrier K u) :=
  standardLogarithmicBarrierAmbient_isSelfConcordantBarrierOn_positiveOrthant.comp_continuousAffineMap
    (lift K u)

theorem closed : ClosedConvexFunction (fenchelPrimalExtension (domain K u) (barrier K u)) := by
  have hs := (self K u).toIsStandardSelfConcordantOn
  apply hs.convexOn.closed_extension_of_log_slacks hs.contDiffOn.continuousOn
    (fun i : Fin n => fun y : K => u i + (y : Eₙ) i)
  · intro i
    exact continuous_const.add ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
      K.subtypeL.continuous)
  · exact fun _ => Iff.rfl
  · exact fun _ _ => rfl

instance fact_closed :
    Fact (ClosedConvexFunction (fenchelPrimalExtension (domain K u) (barrier K u))) :=
  ⟨closed K u⟩

instance positive : HasPositiveDefiniteHessianOn (domain K u) (barrier K u) := by
  have hself : IsSelfConcordantOn (domain K u) (barrier K u) :=
    ⟨1, (self K u).toIsStandardSelfConcordantOn⟩
  apply hself.hasPositiveDefiniteHessianOn_of_no_affine_line
    (closedConvexFunction_fenchelPrimalExtension_iff.mp (closed K u)).1
  intro y v hv hline
  apply hv
  apply Subtype.ext
  ext i
  change (v : Eₙ) i = 0
  by_contra hn
  let t := -(u i + (y : Eₙ) i) / (v : Eₙ) i
  have hp := (mem_domain K u).mp (hline t) i
  change 0 < u i + ((y : Eₙ) i + t * (v : Eₙ) i) at hp
  rw [div_mul_cancel₀ _ hn] at hp
  linarith

theorem closure_subset {y : K} (hy : y ∈ closure (domain K u)) (i : Fin n) :
    0 ≤ u i + (y : Eₙ) i := by
  have hc : Continuous (fun z : K => u i + (z : Eₙ) i) :=
    continuous_const.add ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
      K.subtypeL.continuous)
  exact closure_minimal
    (show domain K u ⊆ {z : K | 0 ≤ u i + (z : Eₙ) i} from
      fun z hz => ((mem_domain K u).mp hz i).le) (isClosed_le continuous_const hc) hy

theorem mem_closure (hu : ∀ i, 0 < u i) {y : K}
    (hy : ∀ i, 0 ≤ u i + (y : Eₙ) i) : y ∈ closure (domain K u) := by
  let a := fun t : ℝ => (1-t) • y
  have ht : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have h : Continuous a := (continuous_const.sub continuous_id).smul continuous_const
    simpa [a] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with t ht₁ ht₂
  refine (mem_domain K u).mpr fun i => ?_
  change 0 < u i + (1-t) * (y : Eₙ) i
  have h₁ := mul_pos (show 0 < t from ht₁) (hu i)
  have h₂ := mul_nonneg (sub_nonneg.mpr (show t < 1 from ht₂).le) (hy i)
  linarith

end LPBarrier
