/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_3_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_64
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_4
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# The fixed distance-oracle obstruction in one dimension

One exact query at the left endpoint already determines the leftmost
point of every closed nonempty candidate box. This rules out the separated
pair required by the former replay invariant, independently of the
lower bound for general convex objectives.
-/

noncomputable section
namespace DistanceReplay

open scoped NesterovInfinity Classical
open FeasibilityResistingOracleState EuclideanSpace

abbrev V := EuclideanSpace ℝ (Fin 1)

def left (R : ℝ) : V := WithLp.toLp 2 fun _ => -R

theorem dist_left {R : ℝ} (x : V) (hx : -R ≤ x 0) :
    dist (left R) x = x 0 + R := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  change ‖-R - x 0‖ = _
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

theorem intersection {R M : ℝ} (hM : 0 < M) {A B : Set V}
    (ha : IsClosed A) (hb : IsClosed B) (hne : A.Nonempty) (hne' : B.Nonempty)
    (hla : ∀ x ∈ A, -R ≤ x 0) (hlb : ∀ x ∈ B, -R ≤ x 0)
    (h : M * Metric.infDist (left R) A = M * Metric.infDist (left R) B) :
    (A ∩ B).Nonempty := by
  obtain ⟨x, hx, he⟩ := ha.exists_infDist_eq_dist hne (left R)
  obtain ⟨y, hy, hf⟩ := hb.exists_infDist_eq_dist hne' (left R)
  rw [he, hf, dist_left x (hla x hx), dist_left y (hlb y hy)] at h
  have hu := mul_left_cancel₀ hM.ne' h
  have hxy : x = y := by
    ext i
    rw [Subsingleton.elim i 0]
    linarith
  exact ⟨x, hx, hxy.symm ▸ hy⟩

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def referenceOracleOfTranscript
    (oracleBase : E → ℝ) (tr : List (E × ℝ)) : E → ℝ :=
  tr.foldl (fun oracle qv ↦ Function.update oracle qv.1 qv.2) oracleBase

structure TranscriptCompatibleSeparatedValuePackage
    (method : Set E → DeterministicValueOracleMethod E)
    (R M : NNReal) (ε : ℝ) (hn : 0 < n) (t : ℕ) where
  oracleBase : E → ℝ
  tr : List (E × ℝ)
  state₁ : FeasibilityResistingOracleState n
  state₂ : FeasibilityResistingOracleState n
  hlen : tr.length = t
  hquery :
    ∀ j (hj : j < tr.length),
      (method (linftyClosedBall R : Set E)).queryAfter
          (referenceOracleOfTranscript oracleBase tr) j =
        (tr.get ⟨j, hj⟩).1
  href :
    ∀ j (hj : j < tr.length),
      referenceOracleOfTranscript oracleBase tr ((tr.get ⟨j, hj⟩).1) =
        (tr.get ⟨j, hj⟩).2
  hstate₁_ref :
    ∀ j (hj : j < tr.length),
      ((fun x : E ↦ (M : ℝ) * Metric.infDist x (state₁.currentBox (R : ℝ) hn))
          ((tr.get ⟨j, hj⟩).1)) =
        (tr.get ⟨j, hj⟩).2
  hstate₂_ref :
    ∀ j (hj : j < tr.length),
      ((fun x : E ↦ (M : ℝ) * Metric.infDist x (state₂.currentBox (R : ℝ) hn))
          ((tr.get ⟨j, hj⟩).1)) =
        (tr.get ⟨j, hj⟩).2
  hsep :
    ∀ u ∈ state₁.currentBox (R : ℝ) hn,
      ∀ v ∈ state₂.currentBox (R : ℝ) hn, 2 * ε / (M : ℝ) < dist u v

def emptyTranscriptCompatibleSeparatedValuePackage
    {R M : NNReal} {ε : ℝ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hn : 0 < n)
    (oracleBase : E → ℝ)
    (state₁ state₂ : FeasibilityResistingOracleState n)
    (hsep :
      ∀ u ∈ state₁.currentBox (R : ℝ) hn,
        ∀ v ∈ state₂.currentBox (R : ℝ) hn, 2 * ε / (M : ℝ) < dist u v) :
    TranscriptCompatibleSeparatedValuePackage method R M ε hn 0 where
  oracleBase := oracleBase
  tr := []
  state₁ := state₁
  state₂ := state₂
  hlen := rfl
  hquery := by
    intro j hj
    exact False.elim (Nat.not_lt_zero _ hj)
  href := by
    intro j hj
    exact False.elim (Nat.not_lt_zero _ hj)
  hstate₁_ref := by
    intro j hj
    exact False.elim (Nat.not_lt_zero _ hj)
  hstate₂_ref := by
    intro j hj
    exact False.elim (Nat.not_lt_zero _ hj)
  hsep := hsep

/-- The invariant asserted at the only unfinished step of the archived proof of 3.50. -/
def ReplayAssertion : Prop :=
  ∀ {R M : NNReal} {ε : ℝ} {T t : ℕ}
    (method : Set E → DeterministicValueOracleMethod E)
    (hn : 0 < n)
    (_hε : 0 < ε)
    (_hM : 0 < (M : ℝ))
    (_hbudget : (T : ℝ) < (n : ℝ) * Real.log ((M : ℝ) * R / (8 * ε)))
    (_ht : t < T)
    (pkg : TranscriptCompatibleSeparatedValuePackage method R M ε hn t)
    (_hpkg : pkg.oracleBase = fun _ : E ↦ 0),
    let oracleRef := referenceOracleOfTranscript pkg.oracleBase pkg.tr
    let q := (method (linftyClosedBall R : Set E)).queryAfter oracleRef t
    ∃ state₁ state₂ : FeasibilityResistingOracleState n,
      ∃ v : ℝ,
        (∀ j (hj : j < pkg.tr.length),
          ((fun x : E ↦ (M : ℝ) * Metric.infDist x (state₁.currentBox (R : ℝ) hn))
              ((pkg.tr.get ⟨j, hj⟩).1)) =
            ((pkg.tr.get ⟨j, hj⟩).2)) ∧
        (∀ j (hj : j < pkg.tr.length),
          ((fun x : E ↦ (M : ℝ) * Metric.infDist x (state₂.currentBox (R : ℝ) hn))
              ((pkg.tr.get ⟨j, hj⟩).1)) =
            ((pkg.tr.get ⟨j, hj⟩).2)) ∧
        ((fun x : E ↦ (M : ℝ) * Metric.infDist x (state₁.currentBox (R : ℝ) hn)) q) = v ∧
        ((fun x : E ↦ (M : ℝ) * Metric.infDist x (state₂.currentBox (R : ℝ) hn)) q) = v ∧
        (∀ u ∈ state₁.currentBox (R : ℝ) hn,
          ∀ v' ∈ state₂.currentBox (R : ℝ) hn, 2 * ε / (M : ℝ) < dist u v')

private abbrev State := FeasibilityResistingOracleState 1
private abbrev lo (s : State) := s.currentLower 1 (by decide) 0
private abbrev hi (s : State) := s.currentUpper 1 (by decide) 0

private theorem upper_bisect (s : State) :
    hi s.keepLowerHalf = (lo s + hi s) / 2 := by
  change Function.update (s.currentUpper 1 (by decide)) (s.nextCoord (by decide))
    (midpoint ℝ (s.currentLower 1 (by decide)) (s.currentUpper 1 (by decide))
      (s.nextCoord (by decide))) 0 = _
  rw [Subsingleton.elim (s.nextCoord (by decide)) 0, Function.update_self,
    pi_midpoint_apply, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
  change (2 : ℝ)⁻¹ * (lo s + hi s) = _
  ring

private theorem lower_bisect (s : State) :
    lo s.keepUpperHalf = (lo s + hi s) / 2 := by
  change Function.update (s.currentLower 1 (by decide)) (s.nextCoord (by decide))
    (midpoint ℝ (s.currentLower 1 (by decide)) (s.currentUpper 1 (by decide))
      (s.nextCoord (by decide))) 0 = _
  rw [Subsingleton.elim (s.nextCoord (by decide)) 0, Function.update_self,
    pi_midpoint_apply, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
  change (2 : ℝ)⁻¹ * (lo s + hi s) = _
  ring

private theorem bounds (s : State) : -1 ≤ lo s ∧ lo s ≤ hi s := by
  induction s with
  | initial =>
    change (-1 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ 1
    norm_num
  | keepLowerHalf s ih =>
    rw [upper_bisect]
    exact ⟨ih.1, show lo s ≤ (lo s + hi s) / 2 by linarith [ih.2]⟩
  | keepUpperHalf s ih =>
    rw [lower_bisect]
    change -1 ≤ (lo s + hi s) / 2 ∧ (lo s + hi s) / 2 ≤ hi s
    constructor <;> linarith [ih.1, ih.2]

private theorem box_data (s : State) :
    IsClosed (s.currentBox 1 (by decide)) ∧ (s.currentBox 1 (by decide)).Nonempty ∧
      ∀ x ∈ s.currentBox 1 (by decide), -1 ≤ x 0 := by
  have h : s.currentBox 1 (by decide) = (fun x : V => x 0) ⁻¹' Set.Icc (lo s) (hi s) := by
    rw [currentBox_eq_currentBounds_set]
    ext x
    exact ⟨fun hx => hx 0, fun hx i => by rw [Subsingleton.elim i 0]; exact hx⟩
  rw [h]
  exact ⟨isClosed_Icc.preimage (by fun_prop), ⟨WithLp.toLp 2 (fun _ => lo s),
    le_rfl, (bounds s).2⟩, fun _ hx => (bounds s).1.trans hx.1⟩

private theorem initial_gap :
    ∀ u ∈ (initial : State).keepLowerHalf.keepLowerHalf.currentBox 1 (by decide),
    ∀ v ∈ (initial : State).keepUpperHalf.keepUpperHalf.currentBox 1 (by decide),
      2 * (1/64 : ℝ) / 1 < dist u v := by
  rw [currentBox_eq_currentBounds_set, currentBox_eq_currentBounds_set]
  intro u hu v hv
  have a : u 0 ≤ hi (initial.keepLowerHalf.keepLowerHalf) := (hu 0).2
  have b : lo (initial.keepUpperHalf.keepUpperHalf) ≤ v 0 := (hv 0).1
  rw [upper_bisect, upper_bisect] at a
  rw [lower_bisect, lower_bisect] at b
  change u 0 ≤ (-1 + (-1 + 1) / 2) / 2 at a
  change ((-1 + 1) / 2 + 1) / 2 ≤ v 0 at b
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  change _ < ‖u 0 - v 0‖
  rw [Real.norm_eq_abs]
  linarith [neg_le_abs (u 0 - v 0)]

/-- The first query of an admissible one-step interaction can already
force both candidate boxes to contain the same point. -/
theorem not_existsSeparatedNextStatesWithValueReplay : ¬ @ReplayAssertion 1 := by
  intro h
  let method : Set V → DeterministicValueOracleMethod V :=
    fun _ => ⟨fun _ => left 1, fun _ => left 1⟩
  let pkg : TranscriptCompatibleSeparatedValuePackage method 1 1 (1/64) (by decide) 0 :=
    emptyTranscriptCompatibleSeparatedValuePackage method (by decide) (fun _ => 0)
      initial.keepLowerHalf.keepLowerHalf initial.keepUpperHalf.keepUpperHalf initial_gap
  have hb : (1 : ℝ) < Real.log (1 * 1 / (8 * (1/64))) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨s, t, v, _, _, hs, ht, hsep⟩ := h (T := 1) method (by decide)
    (by norm_num) (by norm_num) (by simpa using hb) (by decide) pkg rfl
  obtain ⟨a, b, c⟩ := box_data s
  obtain ⟨d, e, f⟩ := box_data t
  obtain ⟨x, hx, hy⟩ := intersection (R := 1) (M := 1) (by norm_num) a d b e c f
    (hs.trans ht.symm)
  have := hsep x hx x hy
  norm_num at this

end DistanceReplay
