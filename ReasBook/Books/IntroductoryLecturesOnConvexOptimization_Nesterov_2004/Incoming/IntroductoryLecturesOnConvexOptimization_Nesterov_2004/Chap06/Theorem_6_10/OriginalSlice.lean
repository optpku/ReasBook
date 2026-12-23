/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Theorem_6_10

/-! # The original one-dimensional slice identity in Theorem 6.10 -/

noncomputable section

open Filter Topology FormalMultilinearSeries RealSymmetricMatrixSpace
open scoped MatrixOrder Matrix.Norms.L2Operator RealSymmetricMatrixSpace ENNReal

namespace AnalyticSymmetricSpectralFunction

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "SymmMat" => 𝕊^n

attribute [local instance 3100] symmetricMatrixNormedAddCommGroup symmetricMatrixNormedSpace
attribute [local instance 3200] AnalyticSymmetricSpectralFunction.symmSemi

private theorem regular {B E : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    [NormOneClass B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] B) (T : B →L[ℝ] ℝ) (a : ℕ → ℝ) (x : E)
    (h : (‖A x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius) :
    ContDiffAt ℝ 2 (fun Y => ∑' k, a k * T ((A Y)^k)) x := by
  let p := ofScalars B a
  have hm : A x ∈ Metric.eball (0:B) p.radius := by
    simpa [p, ofScalars_radius_eq_real, Metric.mem_eball, edist_zero_right] using! h
  have hp : 0 < p.radius := by
    rw [show p = ofScalars B a from rfl, ofScalars_radius_eq_real]
    exact lt_of_le_of_lt bot_le h
  have hc : ContDiffAt ℝ 2 p.sum (A x) :=
    ((p.hasFPowerSeriesOnBall hp).analyticAt_of_mem hm).contDiffAt
  have hd : ContDiffAt ℝ 2 (fun Y => T (p.sum (A Y))) x :=
    T.contDiff.contDiffAt.comp x (hc.comp x A.contDiff.contDiffAt)
  apply hd.congr_of_eventuallyEq
  filter_upwards [A.continuous.continuousAt (Metric.isOpen_eball.mem_nhds hm)] with Y hY
  apply HasSum.tsum_eq
  refine (T.hasSum (p.hasSum hY)).congr_fun ?_
  intro k
  rw [show p = ofScalars B a from rfl, ofScalars_apply_eq, map_smul, smul_eq_mul]

/-- Use the operator norm only on the target algebra of the inclusion.
The domain of the series still carries the Frobenius norm. -/
theorem contDiffAt_powerTraceTsum
    (Φ : AnalyticSymmetricSpectralFunction) (X : SymmMat) (hX : X ∈ Φ.dom) :
    ContDiffAt ℝ 2 (fun Y : SymmMat ↦ ∑' k : ℕ, Φ.coeff k * π[k] Y) X := by
  by_cases hn : n = 0
  · letI : IsEmpty (Fin n) := ⟨fun i => by have := i.isLt; omega⟩
    have he : (fun Y : SymmMat ↦ ∑' k : ℕ, Φ.coeff k * π[k] Y) =
        (fun _ => ∑' k : ℕ, Φ.coeff k * π[k] X) :=
      funext fun Y => by rw [show Y = X from Subtype.ext (Matrix.ext (fun i => isEmptyElim i))]
    rw [he]
    exact contDiffAt_const
  letI : NeZero n := ⟨hn⟩
  let A : SymmMat →L[ℝ] Mat :=
    (Submodule.subtype (selfAdjointMatricesSubmodule (1 : Mat))).toContinuousLinearMap
  let T : Mat →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
  have h := regular A T Φ.coeff X (Φ.opnorm_lt_radius hX)
  have ht (k : ℕ) (Y : SymmMat) : π[k] Y = T ((A Y)^k) := by rw [powerTrace_def]; rfl
  simpa only [ht] using h

local instance ambientFrobenius : NormedAddCommGroup Mat :=
  Matrix.frobeniusNormedAddCommGroup

/-- Restricting to the open interval leaves the second derivative at zero unchanged. -/
theorem fullSlice_iteratedDerivWithin_two_eq_powerTraceTsumIteratedFDeriv_two_of_mem_dom
    (Φ : AnalyticSymmetricSpectralFunction) (X H : SymmMat) (hX : X ∈ Φ.dom)
    {ε ρ σ : ℝ} (hε : 0 < ε) (_hρ : ρ ∈ Φ.scalarDom)
    (_hsliceOp :
      ∀ {u : ℝ}, u ∈ Set.Ioo (-ε) ε →
        X + u • H ∈ Φ.dom ∧ ‖(((X + u • H : SymmMat) : Mat))‖ < ρ ∧
          ‖(X + u • H : SymmMat)‖ < σ) :
    iteratedDerivWithin 2
      (fun t : ℝ ↦ ∑' k : ℕ, Φ.coeff k * π[k] (X + t • H))
      (Set.Ioo (-ε) ε) 0 =
      ((iteratedFDeriv ℝ 2 (fun Y : SymmMat ↦ ∑' k : ℕ, Φ.coeff k * π[k] Y) X) ![H, H]) := by
  let f : SymmMat → ℝ := fun Y => ∑' k : ℕ, Φ.coeff k * π[k] Y
  let line : ℝ → SymmMat := fun t => X + t • H
  have hz : line 0 = X := by simp [line]
  have hf : ContDiffAt ℝ 2 f (line 0) := hz.symm ▸ Φ.contDiffAt_powerTraceTsum X hX
  have hl : ContDiffAt ℝ 2 line 0 := by unfold line; fun_prop
  have hd : deriv line = fun _ => H := by
    ext t : 1
    have h : HasDerivAt line H t := by
      simpa [line] using ((hasDerivAt_id t).smul_const H).const_add X
    exact h.deriv
  have hdd : iteratedDeriv 2 line 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const]
  change iteratedDerivWithin 2 (f ∘ line) _ 0 = iteratedFDeriv ℝ 2 f X ![H,H]
  rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
    (by simpa using hf.comp 0 hl) (show (0:ℝ) ∈ Set.Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε,hε⟩),
    iteratedDeriv_vcomp_two hf hl, hd, hdd, hz]
  simp [iteratedFDeriv_two_apply]

end AnalyticSymmetricSpectralFunction
