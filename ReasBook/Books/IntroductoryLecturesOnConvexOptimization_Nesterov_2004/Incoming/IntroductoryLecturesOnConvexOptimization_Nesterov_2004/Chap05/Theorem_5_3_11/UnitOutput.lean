/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.UnitBound
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_7

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace BarrierPathFollowingScheme

noncomputable section

namespace UnitPenaltyPath

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Set E} {ν : NNReal} {F : E → ℝ} {c : E}
  [hs : IsSelfConcordantBarrierOnWith D ν F]
  [hp : HasPositiveDefiniteHessianOn D F]
  [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]


variable {X : Type*} {P : SetConstrainedMinimizationProblem X}
  {ε : ℝ} {project : D → P.feasibleSet}

/-- The solution is read from the stopping iterate. Its objective value is
compared to every feasible point and to the extended-real infimum. -/
structure Output (c : E) (F : E → ℝ) (D : Set E) (ν : NNReal) (ε : ℝ)
    (P : SetConstrainedMinimizationProblem X) (project : D → P.feasibleSet) where
  certificate : Certificate c F D ν ε
  compare : ∀ y ∈ P.feasibleSet,
    P (project certificate.point) ≤ P y + ε
  approximate : P.IsApproximateMinimizer ε (project certificate.point)

def Output.stopPoint (o : Output c F D ν ε P project) : P.feasibleSet :=
  project o.certificate.point

def Output.stopIndex (o : Output c F D ν ε P project) : ℕ :=
  o.certificate.count

omit hs hp hcl in
theorem Output.stopIndex_le (o : Output c F D ν ε P project) {A R : ℝ}
    (hA : 1 ≤ A) (hν : (ν : ℝ) ≤ A) (hR : A ≤ 3 * R)
    (he : 0 < ε) (he' : ε ≤ R / 2) :
    o.stopIndex ≤ ⌈64 * Real.sqrt A * Real.log (R / ε)⌉₊ :=
  o.certificate.small_bound hA hν hR he he'

theorem approximate_of_compare (x : P.feasibleSet)
    (h : ∀ y ∈ P.feasibleSet, P x ≤ P y + ε) : P.IsApproximateMinimizer ε x := by
  refine ⟨x.2, ?_⟩
  have hle : ((P x - ε : ℝ) : EReal) ≤ P.optimalValue := by
    rw [P.optimalValue_eq_sInf_image]
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    change ((P x - ε : ℝ) : EReal) ≤ (P y : EReal)
    exact_mod_cast (sub_le_iff_le_add.mpr (h y hy))
  have hsum := add_le_add_left hle (ε : EReal)
  simpa only [← EReal.coe_add, sub_add_cancel] using hsum

/-- A finite objective lower bound can be read off at the bottom of
each epigraph fiber. -/
theorem lower_of_feasible (h : P.optimalValue ≠ ⊥) {x : X} (hx : x ∈ P.feasibleSet) :
    P.optimalValue.toReal ≤ P x := by
  simpa using EReal.toReal_le_toReal (P.optimalValue_le_of_mem_feasibleSet hx)
    h (EReal.coe_ne_top _)

/-- A determinant lower bound and a uniform lower bound on the remaining
barrier terms suffice at t = 1. The open slack need not be bounded away
from zero. -/
theorem unit_lower {τ g B R : ℝ} (h : 0 < τ - g) (hb : B ≤ g) :
    2 * B + 1 + R ≤ τ + (g - Real.log (τ - g) + R) := by
  linarith only [hb, Real.log_le_sub_one_of_pos h]

include hs hp hcl

theorem output (P : SetConstrainedMinimizationProblem X) (project : D → P.feasibleSet)
    (hc : c ≠ 0) (hD : D.Nonempty) (hb : BddBelow (centralPathPenaltyObjective c F 1 '' D))
    (hpoint : ∀ x : D, P (project x) = inner ℝ c (x : E))
    (hclose : ∀ y ∈ P.feasibleSet, ∃ z ∈ closure D, inner ℝ c z = P y)
    (he : 0 < ε) : Nonempty (Output c F D ν ε P project) := by
  obtain ⟨p⟩ := exists_certificate (ν := ν) hc hD hb he
  have hcomp (y : X) (hy : y ∈ P.feasibleSet) : P (project p.point) ≤ P y + ε := by
    obtain ⟨z, hz, hv⟩ := hclose y hy
    rw [hpoint, ← hv]
    exact p.gap z hz
  exact ⟨p, hcomp, approximate_of_compare _ hcomp⟩

end UnitPenaltyPath

end
