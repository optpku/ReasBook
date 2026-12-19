/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_4_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.UnitBound
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_5_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_5_2

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

namespace MinimumVolumeEnclosingEllipsoid

open Matrix
open WithLp
open Set Topology Filter
open scoped BigOperators Gradient RealInnerProductSpace RealSymmetricMatrixSpace

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "SymmMat" => 𝕊^n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "TailSpace" => Eₙ × ℝ
local notation "MVEEAmbientSpace" => SymmMat × TailSpace

noncomputable scoped instance instLocalChap05_Theorem_5_4_5_11 : SeminormedAddCommGroup TailSpace :=
  WithLp.seminormedAddCommGroupToProd 2 Eₙ ℝ

noncomputable scoped instance instLocalChap05_Theorem_5_4_5_12 : NormedAddCommGroup TailSpace :=
  WithLp.normedAddCommGroupToProd 2 Eₙ ℝ

noncomputable scoped instance instLocalChap05_Theorem_5_4_5_13 : NormedSpace ℝ TailSpace :=
  WithLp.normedSpaceSeminormedAddCommGroupToProd 2 Eₙ ℝ

noncomputable scoped instance instInnerProductSpaceChap05_Theorem_5_4_5_11 : InnerProductSpace ℝ TailSpace where
  inner x y := inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  norm_sq_eq_re_inner x := by
    rw [WithLp.norm_seminormedAddCommGroupToProd 2 Eₙ ℝ x]
    exact InnerProductSpace.norm_sq_eq_re_inner (WithLp.toLp 2 x)
  conj_inner_symm x y := by
    change inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 x) =
      inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simpa using real_inner_comm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  add_left x y z := by
    change inner ℝ (WithLp.toLp 2 x + WithLp.toLp 2 y) (WithLp.toLp 2 z) =
      inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 z) +
        inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    simpa using! inner_add_left (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)
  smul_left x y r := by
    change inner ℝ (r • WithLp.toLp 2 x) (WithLp.toLp 2 y) =
      r * inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simpa using real_inner_smul_left (WithLp.toLp 2 x) (WithLp.toLp 2 y) r

noncomputable scoped instance instLocalChap05_Theorem_5_4_5_14 : CompleteSpace TailSpace := inferInstance

noncomputable scoped instance instLocalChap05_Theorem_5_4_5_15 : SeminormedAddCommGroup MVEEAmbientSpace :=
  WithLp.seminormedAddCommGroupToProd 2 SymmMat TailSpace

noncomputable scoped instance instLocalChap05_Theorem_5_4_5_16 : NormedAddCommGroup MVEEAmbientSpace :=
  WithLp.normedAddCommGroupToProd 2 SymmMat TailSpace

noncomputable scoped instance instLocalChap05_Theorem_5_4_5_17 : NormedSpace ℝ MVEEAmbientSpace :=
  WithLp.normedSpaceSeminormedAddCommGroupToProd 2 SymmMat TailSpace

noncomputable scoped instance instInnerProductSpaceChap05_Theorem_5_4_5_12 : InnerProductSpace ℝ MVEEAmbientSpace where
  inner x y := inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  norm_sq_eq_re_inner x := by
    rw [WithLp.norm_seminormedAddCommGroupToProd 2 SymmMat TailSpace x]
    exact InnerProductSpace.norm_sq_eq_re_inner (WithLp.toLp 2 x)
  conj_inner_symm x y := by
    change inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 x) =
      inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simpa using real_inner_comm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  add_left x y z := by
    change inner ℝ (WithLp.toLp 2 x + WithLp.toLp 2 y) (WithLp.toLp 2 z) =
      inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 z) +
        inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    simpa using! inner_add_left (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)
  smul_left x y r := by
    change inner ℝ (r • WithLp.toLp 2 x) (WithLp.toLp 2 y) =
      r * inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simpa using real_inner_smul_left (WithLp.toLp 2 x) (WithLp.toLp 2 y) r

/- Theorem 5.4.5.1 lies in the minimum-volume enclosing-ellipsoid / barrier path-following domain.

Sampled owner-style declarations in this domain:
* `minimumVolumeEnclosingEllipsoidProblem` in `Chap05/Definition_5_4_5_1`, the source-facing
  owner of the MVEE feasible set and objective;
* `minimumVolumeEnclosingEllipsoidBarrierDomain`,
  `minimumVolumeEnclosingEllipsoidBarrierAmbient`, and
  `minimumVolumeEnclosingEllipsoidBarrier` in `Chap05/Definition_5_4_5_2`, the source-facing
  strict-domain MVEE barrier API;
* `logDetBarrierAmbient` in `Chap05/Definition_5_4_4_5`, the chapter bridge for the
  `-\log \det` contribution on symmetric matrices;
* `BarrierPathFollowingScheme` in `Chap05/Definition_5_3_4_1`, the chapter owner for the
  short-step path-following data.

Best owner abstraction:
* source-facing: the MVEE problem and barrier on strict-cone triples `(H, v, τ)`;
* core/canonical: `BarrierPathFollowingScheme`;
* bridge/view: the ambient symmetric-matrix product `𝕊^n × Eₙ × ℝ`, used only to host the
  self-concordant-barrier assumption needed by the path-following scheme.

Primitive data:
* the finite point family `a`.

Derived API:
* the raw ambient owner barrier from `Definition_5_4_5_2`, used directly on
  `𝕊^n × Eₙ × ℝ`;
* the path-following existence theorem.

This file therefore does not introduce a second public MVEE barrier owner. It uses a local
`L²` inner-product structure on the raw ambient product `𝕊^n × Eₙ × ℝ`, so that the theorem can
be stated directly on the owner ambient domain and ambient barrier from `Definition_5_4_5_2`
without exporting a parallel `WithLp` wrapper type. This is the ambient inner-product space
required by
`BarrierPathFollowingScheme`.
-/

section

variable (a : ι → EuclideanSpace ℝ (Fin n))

local notation "F" => minimumVolumeEnclosingEllipsoidBarrierAmbient (n := n) a
local notation "P" => minimumVolumeEnclosingEllipsoidProblem (n := n) a
local notation "𝒟" => minimumVolumeEnclosingEllipsoidBarrierAmbientDomain (n := n) a

local notation "cτ" =>
  ((0 : SymmMat), (0 : Eₙ), (1 : ℝ))

-- Proof sketch: specialize the standard short-step path-following existence and complexity theory
-- to the MVEE objective vector `cτ` and to the owner ambient barrier `F` from
-- `Definition_5_4_5_2`.

/-- Helper for Theorem 5.4.5.1: on `ℝ`, the real inner product is ordinary multiplication. -/
@[simp] theorem real_inner_eq_mul (s t : ℝ) :
    inner ℝ s t = s * t := by
  -- Rewrite the scalar inner product through the canonical basis vector `1 : ℝ`.
  calc
    inner ℝ s t = inner ℝ (s • (1 : ℝ)) t := by simp
    _ = s * inner ℝ (1 : ℝ) t := by rw [real_inner_smul_left]
    _ = s * t := by
          congr 1
          calc
            inner ℝ (1 : ℝ) t = inner ℝ (1 : ℝ) (t • (1 : ℝ)) := by simp
            _ = t * inner ℝ (1 : ℝ) (1 : ℝ) := by rw [inner_smul_right]
            _ = t := by simp

/-- Helper for Theorem 5.4.5.1: the scalar direction on `Eₙ × ℝ` extracts the final `ℝ`
coordinate under the local `WithLp` inner-product structure. -/
theorem inner_tailUnit_eq_snd
    (x : TailSpace) :
    inner ℝ (((0 : Eₙ), (1 : ℝ)) : TailSpace) x = x.2 := by
  rcases x with ⟨v, τ⟩
  -- Rewrite the local `WithLp` product inner product down to its scalar component.
  change
    inner ℝ (WithLp.toLp 2 (((0 : Eₙ), (1 : ℝ)) : TailSpace))
      (WithLp.toLp 2 ((v, τ) : TailSpace)) = τ
  simpa using real_inner_eq_mul (1 : ℝ) τ

/-- Helper for Theorem 5.4.5.1: the ambient objective direction `cτ` extracts the `τ`
coordinate under the local `WithLp` inner-product structure on `𝕊ⁿ × Eₙ × ℝ`. -/
theorem inner_cτ_eq_tau
    (x : MVEEAmbientSpace) :
    inner ℝ cτ x = x.2.2 := by
  rcases x with ⟨H, v, τ⟩
  -- Rewrite the ambient `WithLp` pairing to the tail-space component extracted above.
  change
    inner ℝ
        (WithLp.toLp 2
          (((0 : SymmMat), (((0 : Eₙ), (1 : ℝ)) : TailSpace)) : MVEEAmbientSpace))
        (WithLp.toLp 2 ((H, ((v, τ) : TailSpace)) : MVEEAmbientSpace)) = τ
  simpa using inner_tailUnit_eq_snd ((v, τ) : TailSpace)

/-- Helper for Theorem 5.4.5.1: ambient strict-domain membership of a raw triple already implies
the weak owner inequalities `-log det H ≤ τ` and `‖H aᵢ - v‖ ≤ 1`. -/
theorem ambientTriple_mem_feasibleSet_formula
    (a : ι → Eₙ)
    {H : SymmMat} {v : Eₙ} {τ : ℝ}
    (hx : (H, v, τ) ∈ minimumVolumeEnclosingEllipsoidBarrierAmbientDomain a) :
    -Real.log (H : Mat).det ≤ τ ∧
      ∀ i : ι, ‖((H : Mat).toEuclideanLin (a i) - v : Eₙ)‖ ≤ 1 := by
  rcases (mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff
    a H v τ).1 hx with ⟨_, hτ, hslack⟩
  constructor
  · -- Rewrite the strict epigraph slack into the weak owner determinant inequality.
    have hτ'' : 0 < τ + Real.log (H : Mat).det := by
      simpa [logDetBarrierAmbient_apply] using hτ
    have hτ' : -Real.log (H : Mat).det < τ := by
      linarith
    exact le_of_lt hτ'
  · intro i
    let z : Eₙ := ((H : Mat).toEuclideanLin (a i) - v)
    have hslack' : 0 < 1 - ‖z‖ ^ (2 : ℕ) := by
      simpa [z] using hslack i
    have hnorm_lt : ‖z‖ < 1 := by
      nlinarith [norm_nonneg z]
    simpa [z] using le_of_lt hnorm_lt

/-- Helper for Theorem 5.4.5.1: once the shape coordinate is bundled back into `𝕊ⁿ₊₊`, the raw
ambient weak inequalities become owner feasible-set membership. -/
theorem ambientTriple_mem_feasibleSet
    (a : ι → Eₙ)
    {H : SymmMat} {v : Eₙ} {τ : ℝ}
    (hx : (H, v, τ) ∈ minimumVolumeEnclosingEllipsoidBarrierAmbientDomain a) :
    (((⟨H, ((mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff a H v τ).1 hx).1⟩ :
        𝕊^n₊₊), v, τ) : 𝕊^n₊₊ × Eₙ × ℝ) ∈
      (minimumVolumeEnclosingEllipsoidProblem a).feasibleSet := by
  refine
    (mem_minimumVolumeEnclosingEllipsoidProblem_feasibleSet_iff_formula
      a
      (⟨H, ((mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff a H v τ).1 hx).1⟩ :
        𝕊^n₊₊)
      v τ).2 ?_
  -- Route correction: first prove the raw weak inequalities on the ambient coordinates, then
  -- rewrite them through the owner carrier bundled by the strict-cone membership proof.
  simpa [StrictPositiveSemidefiniteCone.toMatrix_def] using
    ambientTriple_mem_feasibleSet_formula a hx

/-- The canonical feasible point of the MVEE problem attached to an ambient strict barrier
point. -/
def ambientPointToFeasiblePoint
    (x : 𝒟) : (P).feasibleSet :=
  -- Bundle the raw ambient triple using the canonical strict-cone witness recovered from `x.2`.
  ⟨((⟨x.1.1,
        ((mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff
          (n := n) a x.1.1 x.1.2.1 x.1.2.2).1 x.2).1⟩ : 𝕊^n₊₊), x.1.2.1, x.1.2.2),
    ambientTriple_mem_feasibleSet (a := a) x.2⟩

/-- Helper for Theorem 5.4.5.1: shrinking both the shape variable and the center of a feasible
MVEE triple produces a strict ambient barrier-domain point. -/
theorem scaledFeasiblePoint_mem_barrierAmbientDomain
    (a : ι → Eₙ)
    {H : 𝕊^n₊₊} {v : Eₙ} {τ s : ℝ}
    (hfeas : (H, v, τ) ∈ (minimumVolumeEnclosingEllipsoidProblem a).feasibleSet)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ((((1 - s) • (H : SymmMat)), (1 - s) • v,
        τ - (n + 1 : ℝ) * Real.log (1 - s)) : MVEEAmbientSpace) ∈
      minimumVolumeEnclosingEllipsoidBarrierAmbientDomain a := by
  have hfeasFormula :=
    (mem_minimumVolumeEnclosingEllipsoidProblem_feasibleSet_iff_formula a H v τ).1 hfeas
  rw [mem_minimumVolumeEnclosingEllipsoidBarrierAmbientDomain_iff]
  constructor
  · -- Positive scalar scaling preserves positive definiteness of the shape matrix.
    refine mem_strictPositiveSemidefiniteCone_of_posDef ?_
    simpa [Algebra.smul_def] using
      (strictPositiveSemidefiniteCone_posDef H).smul (sub_pos.mpr hs.2)
  constructor
  · -- The logarithmic correction leaves one extra `-log (1 - s)` unit of epigraph slack.
    have hdetH_pos : 0 < ((((H : SymmMat) : Mat)).det) := by
      simpa using (strictPositiveSemidefiniteCone_posDef H).det_pos
    have hlog_smul :
        Real.log
            ((((((1 - s) • (H : SymmMat)) : SymmMat) : Mat)).det) =
          (n : ℝ) * Real.log (1 - s) + Real.log ((((H : SymmMat) : Mat)).det) := by
      rw [show ((((((1 - s) • (H : SymmMat)) : SymmMat) : Mat)).det) =
          (1 - s) ^ n * ((((H : SymmMat) : Mat)).det) by
            simpa [Algebra.smul_def] using
              (Matrix.det_smul (((H : SymmMat) : Mat)) (1 - s))]
      rw [Real.log_mul
        (ne_of_gt (show 0 < (1 - s) ^ n by
          exact pow_pos (sub_pos.mpr hs.2) _))
        (ne_of_gt hdetH_pos)]
      rw [← Real.rpow_natCast]
      rw [Real.log_rpow (sub_pos.mpr hs.2)]
    have hbase : 0 ≤ τ + Real.log ((((H : SymmMat) : Mat)).det) := by
      have hτ : -Real.log ((((H : SymmMat) : Mat)).det) ≤ τ := by
        simpa [StrictPositiveSemidefiniteCone.toMatrix_def] using hfeasFormula.1
      linarith
    have hlog_neg : Real.log (1 - s) < 0 := by
      have hs_pos : 0 < 1 - s := sub_pos.mpr hs.2
      have hs_lt_one : 1 - s < 1 := by
        linarith [hs.1]
      exact Real.log_neg hs_pos hs_lt_one
    have hepigraph_slack :
        0 < τ - (n + 1 : ℝ) * Real.log (1 - s) -
          logDetBarrierAmbient n ((1 - s) • (H : SymmMat)) := by
      rw [logDetBarrierAmbient_apply, hlog_smul]
      linarith
    exact hepigraph_slack
  · intro i
    have hs_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have hs_lt_one : 1 - s < 1 := by
      linarith [hs.1]
    let z : Eₙ := ((((H : SymmMat) : Mat)).toEuclideanLin (a i) - v)
    let zScaled : Eₙ :=
      ((((((1 - s) • (H : SymmMat)) : SymmMat) : Mat)).toEuclideanLin (a i) - (1 - s) • v)
    have hscaled_apply : zScaled = (1 - s) • z := by
      simp [z, zScaled, Matrix.toEuclideanLin_apply, Matrix.smul_mulVec, smul_sub]
    have hscaled_norm : ‖zScaled‖ = (1 - s) * ‖z‖ := by
      calc
        ‖zScaled‖ = ‖(1 - s) • z‖ := by rw [hscaled_apply]
        _ = |1 - s| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = (1 - s) * ‖z‖ := by rw [abs_of_pos hs_pos]
    have hmul_le : (1 - s) * ‖z‖ ≤ (1 - s) * 1 := by
      have hnorm_le : ‖z‖ ≤ 1 := by
        simpa [z, StrictPositiveSemidefiniteCone.toMatrix_def] using hfeasFormula.2 i
      exact mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hs_pos)
    have hscaled_lt : ‖zScaled‖ < 1 := by
      rw [hscaled_norm]
      have hlt : (1 - s) * (1 : ℝ) < 1 := by
        nlinarith
      exact lt_of_le_of_lt hmul_le hlt
    have hstrict_slack : 0 < 1 - ‖zScaled‖ ^ (2 : ℕ) := by
      nlinarith [norm_nonneg zScaled, hscaled_lt]
    simpa [zScaled] using hstrict_slack

/-- Helper for Theorem 5.4.5.1: every feasible MVEE triple lies in the closure of the strict
ambient barrier domain `𝒟`. -/
theorem scaledFeasiblePath_tendsto
    (H : 𝕊^n₊₊) (v : Eₙ) (τ : ℝ) :
    Tendsto
      (fun s : ℝ ↦
        ((((1 - s) • (H : SymmMat)), (1 - s) • v,
            τ - (n + 1 : ℝ) * Real.log (1 - s)) : MVEEAmbientSpace))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((((H : SymmMat), v, τ) : MVEEAmbientSpace))) := by
  let path : ℝ → MVEEAmbientSpace := fun s ↦
    ((((1 - s) • (H : SymmMat)), (1 - s) • v,
        τ - (n + 1 : ℝ) * Real.log (1 - s)) : MVEEAmbientSpace)
  have hpath0 : Tendsto path (𝓝 (0 : ℝ)) (𝓝 (path 0)) := by
    have hlogT :
        Tendsto (fun s : ℝ ↦ Real.log (1 - s)) (𝓝 0) (𝓝 (Real.log (1 : ℝ))) := by
      have hinnerT : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝 0) (𝓝 (1 : ℝ)) := by
        simpa using (show ContinuousAt (fun s : ℝ ↦ 1 - s) 0 by fun_prop).tendsto
      exact (Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp hinnerT
    have hlog : ContinuousAt (fun s : ℝ ↦ Real.log (1 - s)) 0 := by
      change Tendsto (fun s : ℝ ↦ Real.log (1 - s)) (𝓝 0) (𝓝 (Real.log (1 - 0)))
      simpa using hlogT
    have hpathCont : ContinuousAt path 0 := by
      have hH : ContinuousAt (fun s : ℝ ↦ (1 - s) • (H : SymmMat)) 0 := by
        fun_prop
      have hv : ContinuousAt (fun s : ℝ ↦ (1 - s) • v) 0 := by
        fun_prop
      have hτ : ContinuousAt (fun s : ℝ ↦ τ - (n + 1 : ℝ) * Real.log (1 - s)) 0 := by
        exact continuousAt_const.sub (continuousAt_const.mul hlog)
      have htail : ContinuousAt (fun s : ℝ ↦ ((1 - s) • v, τ - (n + 1 : ℝ) * Real.log (1 - s))) 0 := by
        exact hv.prodMk hτ
      simpa [path] using hH.prodMk htail
    -- First obtain ordinary continuity at `0`, then restrict to the right-neighborhood filter.
    exact hpathCont.tendsto
  simpa [path] using
    (hpath0.mono_left nhdsWithin_le_nhds :
      Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 (path 0)))

/-- Helper for Theorem 5.4.5.1: every feasible MVEE triple lies in the closure of the strict
ambient barrier domain `𝒟`. -/
theorem mem_closure_barrierAmbientDomain_of_mem_feasibleSet
    (H : 𝕊^n₊₊) (v : Eₙ) (τ : ℝ)
    (hfeas : (H, v, τ) ∈ (P).feasibleSet) :
    ((((H : SymmMat), v, τ) : MVEEAmbientSpace)) ∈ closure 𝒟 := by
  have hpath :
      Tendsto
        (fun s : ℝ ↦
          ((((1 - s) • (H : SymmMat)), (1 - s) • v,
              τ - (n + 1 : ℝ) * Real.log (1 - s)) : MVEEAmbientSpace))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((((H : SymmMat), v, τ) : MVEEAmbientSpace))) := by
    -- Freeze the closure-approximation path in one normal form before using it downstream.
    simpa using scaledFeasiblePath_tendsto (H := H) v τ
  have hpath_mem :
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ((((1 - s) • (H : SymmMat)), (1 - s) • v,
            τ - (n + 1 : ℝ) * Real.log (1 - s)) : MVEEAmbientSpace) ∈ 𝒟 := by
    have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with s hs
    -- Positive times along the path are strictly feasible by the scaling lemma above.
    exact
      scaledFeasiblePoint_mem_barrierAmbientDomain
        (a := a) (H := H) (v := v) (τ := τ) (s := s) hfeas hs
  -- The strict interior path converges to the original feasible boundary point.
  exact mem_closure_of_tendsto hpath hpath_mem

/-- Helper for Theorem 5.4.5.1: every feasible MVEE point canonically determines a point of
`closure 𝒟` in the ambient path-following space. -/
def feasiblePointClosurePoint
    (y : 𝕊^n₊₊ × Eₙ × ℝ)
    (hy : y ∈ (P).feasibleSet) :
    closure 𝒟 := by
  -- Repackage the closure-membership theorem as a canonical closure-domain point.
  refine ⟨(((y.1 : SymmMat), y.2.1, y.2.2) : MVEEAmbientSpace), ?_⟩
  -- The feasible MVEE inequalities already give the approximating strict-domain path.
  exact mem_closure_barrierAmbientDomain_of_mem_feasibleSet a y.1 y.2.1 y.2.2 hy

/-- Helper for Theorem 5.4.5.1: evaluating `⟪cτ, ·⟫` on the canonical closure point attached to a
feasible MVEE triple recovers the source-facing objective value `τ`. -/
theorem inner_cτ_feasiblePointClosure_eq_objective
    (y : 𝕊^n₊₊ × Eₙ × ℝ)
    (hy : y ∈ (P).feasibleSet) :
    inner ℝ cτ ((((y.1 : SymmMat), y.2.1, y.2.2) : MVEEAmbientSpace)) = P y := by
  -- The canonical closure wrapper does not change the ambient coordinates, so only the `cτ`
  -- rewrite and the source objective formula remain.
  rcases y with ⟨H, v, τ⟩
  simp [inner_cτ_eq_tau, minimumVolumeEnclosingEllipsoidProblem_objective_apply]

end

end MinimumVolumeEnclosingEllipsoid

end
