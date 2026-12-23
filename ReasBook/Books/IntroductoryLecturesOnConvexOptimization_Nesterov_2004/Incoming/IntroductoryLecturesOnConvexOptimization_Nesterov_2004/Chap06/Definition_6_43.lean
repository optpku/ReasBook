/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_42
import ReasLib.Analysis.Matrix.SpectralPowerSeries

open RealSymmetricMatrixSpace
open scoped BigOperators RealSymmetricMatrixSpace

noncomputable section

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_43.lean
Definition 6.43. A real power series with positive convergence radius and nonnegative
coefficients from degree two induces a scalar function on its open interval of convergence.
Summing over the eigenvalues gives the symmetric-matrix spectral function, whose power-series
expansion uses the traces of the corresponding matrix powers. -/
#check (_root_.AnalyticSymmetricSpectralFunction : Type)

namespace AnalyticSymmetricSpectralFunction

/-- An analytic symmetric spectral function can be evaluated as its induced scalar function. -/
instance instCoeFun : CoeFun AnalyticSymmetricSpectralFunction (fun _ ↦ ℝ → ℝ) where
  coe Φ := Φ.scalarFun

variable (Φ : AnalyticSymmetricSpectralFunction)

/-- Evaluating `Φ` as a function returns the canonical scalar-series sum attached to its
coefficients. -/
@[simp] theorem coe_apply (τ : ℝ) :
    Φ τ = FormalMultilinearSeries.ofScalarsSum Φ.coeff τ :=
  rfl

end AnalyticSymmetricSpectralFunction

#check (_root_.AnalyticSymmetricSpectralFunction.mk :
  ∀ a : ℕ → ℝ, 0 < (FormalMultilinearSeries.ofScalars ℝ a).radius →
    (∀ k : ℕ, 2 ≤ k → 0 ≤ a k) → AnalyticSymmetricSpectralFunction)

#check (fun (a : ℕ → ℝ) (hr : 0 < (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (ha : ∀ k : ℕ, 2 ≤ k → 0 ≤ a k) ↦
  (rfl : AnalyticSymmetricSpectralFunction.coeff ⟨a, hr, ha⟩ = a))

#check (_root_.AnalyticSymmetricSpectralFunction.coeff :
  AnalyticSymmetricSpectralFunction → ℕ → ℝ)

#check (_root_.AnalyticSymmetricSpectralFunction.has_pos_radius :
  ∀ Φ : AnalyticSymmetricSpectralFunction, 0 < (FormalMultilinearSeries.ofScalars ℝ Φ.coeff).radius)

#check (_root_.AnalyticSymmetricSpectralFunction.coeff_nonneg :
  ∀ (Φ : AnalyticSymmetricSpectralFunction) (k : ℕ), 2 ≤ k → 0 ≤ Φ.coeff k)

#check (_root_.AnalyticSymmetricSpectralFunction.radius :
  AnalyticSymmetricSpectralFunction → ENNReal)

#check (_root_.AnalyticSymmetricSpectralFunction.radius_pos :
  ∀ Φ : AnalyticSymmetricSpectralFunction, 0 < Φ.radius)

#check (_root_.AnalyticSymmetricSpectralFunction.scalarDom :
  AnalyticSymmetricSpectralFunction → Set ℝ)

#check (_root_.AnalyticSymmetricSpectralFunction.scalarFun :
  AnalyticSymmetricSpectralFunction → ℝ → ℝ)

#check (_root_.AnalyticSymmetricSpectralFunction.dom :
  AnalyticSymmetricSpectralFunction → ∀ {n : ℕ}, Set (𝕊^n))

#check (_root_.AnalyticSymmetricSpectralFunction.mem_dom_iff :
  ∀ (Φ : AnalyticSymmetricSpectralFunction) {n : ℕ} {X : 𝕊^n},
    X ∈ Φ.dom ↔ ∀ i : Fin n, eigenvalues X i ∈ Φ.scalarDom)

#check (_root_.AnalyticSymmetricSpectralFunction.matrixFun :
  AnalyticSymmetricSpectralFunction → ∀ {n : ℕ}, 𝕊^n → ℝ)

#check (_root_.AnalyticSymmetricSpectralFunction.matrixFun_apply :
  ∀ (Φ : AnalyticSymmetricSpectralFunction) {n : ℕ} {X : 𝕊^n},
    Φ.matrixFun X = ∑ i : Fin n, FormalMultilinearSeries.ofScalarsSum Φ.coeff (eigenvalues X i))

#check (_root_.AnalyticSymmetricSpectralFunction.hasFPowerSeriesOnBall :
  ∀ Φ : AnalyticSymmetricSpectralFunction,
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum Φ.coeff)
      (FormalMultilinearSeries.ofScalars ℝ Φ.coeff) 0 Φ.radius)

#check (_root_.AnalyticSymmetricSpectralFunction.scalar_hasSum :
  ∀ (Φ : AnalyticSymmetricSpectralFunction) {τ : ℝ}, τ ∈ Φ.scalarDom →
    HasSum (fun k : ℕ ↦ Φ.coeff k * τ ^ k) (Φ τ))

#check (_root_.AnalyticSymmetricSpectralFunction.matrixFun_hasSum_powerTrace :
  ∀ (Φ : AnalyticSymmetricSpectralFunction) {n : ℕ} {X : 𝕊^n}, X ∈ Φ.dom →
    HasSum (fun k : ℕ ↦ Φ.coeff k * π[k] X) (Φ.matrixFun X))
