/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.UniqueMinimum
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_53

/-! # Differentiating the regularized support function, (7.3.3)–(7.3.4)

The active domain in §7.3 is the intersection of a closed convex set
with the open barrier domain. It is locally closed. We only need convexity
and continuity of the penalty there, plus uniqueness at the specified point.
-/

noncomputable section

open scoped Gradient

universe u

section DualOwner

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (hatP : Set E) (F : E → ℝ) (x0 : E) (β : {β : ℝ // 0 < β})

/-- At a maximizer the supremum is the shifted payoff. -/
lemma supportFunctionApproximation_value_eq_of_memArgmax
    {s : StrongDual ℝ E} {x : E}
    (hx_argmax : x ∈ Argmaxβ hatP F β s) :
    Uβ hatP F x0 β s = s (x - x0) - β * (F x - F x0) := by
  rw [Argmaxβ, mem_smoothedPrimalObjectiveArgmax_iff] at hx_argmax
  rcases hx_argmax with ⟨hx_hatP, hx_max⟩
  have hgreatest :
      IsGreatest ((fun v : E ↦ s v - (β : ℝ) * F v) '' hatP) (s x - (β : ℝ) * F x) := by
    refine ⟨⟨x, hx_hatP, rfl⟩, ?_⟩
    intro z hz
    rcases hz with ⟨v, hv_hatP, rfl⟩
    simpa [smoothedPrimalObjectiveMaximand] using (isMaxOn_iff.mp hx_max) v hv_hatP
  -- Replace the conditional supremum by the attained active value.
  rw [Uβ_apply, hgreatest.csSup_eq, map_sub, mul_sub]
  ring

lemma argmaxBeta_iff_score {s : StrongDual ℝ E} {x : E} :
    x ∈ Argmaxβ hatP F β s ↔
    x ∈ hatP ∧ ∀ y ∈ hatP, s y - (β : ℝ) * F y ≤ s x - (β : ℝ) * F x := by
  simp only [Argmaxβ, mem_smoothedPrimalObjectiveArgmax_iff, isMaxOn_iff,
    smoothedPrimalObjectiveMaximand]
  simp

/-- The local version needs neither compactness of the active domain
nor a choice of the maximizers at nearby dual arguments. -/
theorem supportFunctionApproximation_hasFDerivAt_at_unique
    (hcv : ConvexOn ℝ hatP F) (hct : ContinuousOn F hatP)
    (hlc : IsLocallyClosed hatP) {s : StrongDual ℝ E} {x : E}
    (hx : x ∈ Argmaxβ hatP F β s)
    (hu : ∀ y, y ∈ Argmaxβ hatP F β s → y = x) :
    HasFDerivAt (Uβ hatP F x0 β) (ContinuousLinearMap.apply ℝ ℝ (x - x0)) s := by
  obtain ⟨hxS, hm⟩ := (argmaxBeta_iff_score hatP F β).mp hx
  have hstrict : ∀ y ∈ hatP, y ≠ x → s y - (β : ℝ) * F y < s x - (β : ℝ) * F x := by
    intro y hy hyx
    apply lt_of_le_of_ne (hm y hy)
    intro h
    exact hyx (hu y ((argmaxBeta_iff_score hatP F β).mpr
      ⟨hy, fun z hz => (hm z hz).trans h.ge⟩))
  have hpen : ConvexOn ℝ hatP (fun y => (β : ℝ) * F y) := hcv.smul β.2.le
  rw [show Uβ hatP F x0 β = (fun t : StrongDual ℝ E =>
    -t x0 + (β : ℝ) * F x0 + sSup ((fun y : E => t y - (β : ℝ) * F y) '' hatP))
    from funext (Uβ_apply hatP F x0 β)]
  exact hpen.hasFDerivAt_shifted_sup_of_unique (continuousOn_const.mul hct)
    hlc (Set.Subset.refl hatP) hxS hstrict x0

/-- Formula (7.3.4) at an arbitrary dual point. -/
theorem supportFunctionApproximation_hasFDerivAt_of_unique_argmax
    (hcv : ConvexOn ℝ hatP F) (hct : ContinuousOn F hatP) (hlc : IsLocallyClosed hatP)
    (uStar : StrongDual ℝ E → E)
    (huStar : ∀ s : StrongDual ℝ E, uStar s ∈ Argmaxβ hatP F β s)
    (huStar_unique :
      ∀ s : StrongDual ℝ E, ∀ u : E, u ∈ Argmaxβ hatP F β s → u = uStar s)
    (s : StrongDual ℝ E) :
    HasFDerivAt (Uβ hatP F x0 β) (ContinuousLinearMap.apply ℝ ℝ (uStar s - x0)) s := by
  exact supportFunctionApproximation_hasFDerivAt_at_unique hatP F x0 β hcv hct hlc
    (huStar s) (huStar_unique s)

/-- Proposition 7.28, differentiability and the derivative formula. -/
theorem supportFunctionApproximation_differentiable_and_hasFDerivAt_of_unique_argmax
    (hcv : ConvexOn ℝ hatP F) (hct : ContinuousOn F hatP) (hlc : IsLocallyClosed hatP)
    (hx0 : x0 ∈ hatP)
    (uStar : StrongDual ℝ E → E)
    (huStar : ∀ s : StrongDual ℝ E, uStar s ∈ Argmaxβ hatP F β s)
    (huStar_unique :
      ∀ s : StrongDual ℝ E, ∀ u : E, u ∈ Argmaxβ hatP F β s → u = uStar s) :
    Differentiable ℝ (Uβ hatP F x0 β) ∧
      ∀ s : StrongDual ℝ E,
        HasFDerivAt (Uβ hatP F x0 β)
          (ContinuousLinearMap.apply ℝ ℝ (uStar s - x0)) s := by
  let _ := hx0
  constructor
  · -- The pointwise unique-argmax derivative bridge gives differentiability everywhere.
    intro s
    exact
      (supportFunctionApproximation_hasFDerivAt_of_unique_argmax
        hatP F x0 β hcv hct hlc uStar huStar huStar_unique s).differentiableAt
  · -- Reuse the same bridge with the chosen selector `uStar`.
    intro s
    exact
      supportFunctionApproximation_hasFDerivAt_of_unique_argmax
        hatP F x0 β hcv hct hlc uStar huStar huStar_unique s

/-- The positive support-function approximation `U_β` is differentiable when
its canonical argmax set admits a unique selector. -/
-- Proof sketch: apply the source-facing Proposition 7.28 statement and project
-- its differentiability conclusion.
theorem supportFunctionApproximation_differentiable_of_unique_argmax
    (hcv : ConvexOn ℝ hatP F) (hct : ContinuousOn F hatP) (hlc : IsLocallyClosed hatP)
    (hx0 : x0 ∈ hatP)
    (uStar : StrongDual ℝ E → E)
    (huStar : ∀ s : StrongDual ℝ E, uStar s ∈ Argmaxβ hatP F β s)
    (huStar_unique :
      ∀ s : StrongDual ℝ E, ∀ u : E, u ∈ Argmaxβ hatP F β s → u = uStar s) :
    Differentiable ℝ (Uβ hatP F x0 β) := by
  -- Project the differentiability component from the source-facing package theorem.
  exact
    (supportFunctionApproximation_differentiable_and_hasFDerivAt_of_unique_argmax
      hatP F x0 β hcv hct hlc hx0 uStar huStar huStar_unique).1

end DualOwner

section HilbertBridge

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (hatP : Set E) (F : E → ℝ) (x0 : E) (β : {β : ℝ // 0 < β})

-- lean_leansearch recall: `HasFDerivAt.hasGradientAt` is the canonical bridge
-- from Fréchet derivatives to gradients and requires a complete inner-product
-- space; finite-dimensional Euclidean spaces supply that context.
-- Proof sketch: pull the dual-owner derivative back along
-- `InnerProductSpace.toDual ℝ E`; the representing vector remains `u - x₀`.
/-- The Hilbert-space pullback of `U_β` has gradient `u - x₀` at `s` whenever
the canonical argmax owner admits the global unique selector `uStar`. -/
theorem supportFunctionApproximation_hasGradientAt_of_unique_argmax
    (hcv : ConvexOn ℝ hatP F) (hct : ContinuousOn F hatP) (hlc : IsLocallyClosed hatP)
    (uStar : StrongDual ℝ E → E)
    (huStar : ∀ s : StrongDual ℝ E, uStar s ∈ Argmaxβ hatP F β s)
    (huStar_unique :
      ∀ s : StrongDual ℝ E, ∀ u : E, u ∈ Argmaxβ hatP F β s → u = uStar s)
    (s : E) :
    HasGradientAt
      (fun t : E ↦ Uβ hatP F x0 β ((InnerProductSpace.toDual ℝ E) t))
      (uStar ((InnerProductSpace.toDual ℝ E) s) - x0)
      s := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual :
      HasFDerivAt (Uβ hatP F x0 β)
        (ContinuousLinearMap.apply ℝ ℝ (uStar ((InnerProductSpace.toDual ℝ E) s) - x0))
        ((InnerProductSpace.toDual ℝ E) s) :=
    supportFunctionApproximation_hasFDerivAt_of_unique_argmax
      hatP F x0 β hcv hct hlc uStar huStar huStar_unique ((InnerProductSpace.toDual ℝ E) s)
  have hpullback :
      HasFDerivAt
        (fun t : E ↦ Uβ hatP F x0 β ((InnerProductSpace.toDual ℝ E) t))
        ((ContinuousLinearMap.apply ℝ ℝ (uStar ((InnerProductSpace.toDual ℝ E) s) - x0)).comp
          ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap))
        s := by
    -- Pull the dual-owner derivative back through the Riesz map `toDual`.
    exact
      (hdual.comp s
        ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt)
  -- Identify the pulled-back Fréchet derivative with the gradient vector `u - x₀`.
  convert! hpullback using 1
  ext v
  simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- Hilbert/Riesz bridge: under the unique-argmax hypothesis, the gradient of
the pulled-back support-function approximation is `u^*_β(s) - x₀`. -/
-- Proof sketch: extract the gradient from the pulled-back `HasGradientAt`
-- statement.
theorem gradient_supportFunctionApproximation_eq_of_unique_argmax
    (hcv : ConvexOn ℝ hatP F) (hct : ContinuousOn F hatP) (hlc : IsLocallyClosed hatP)
    (uStar : StrongDual ℝ E → E)
    (huStar : ∀ s : StrongDual ℝ E, uStar s ∈ Argmaxβ hatP F β s)
    (huStar_unique :
      ∀ s : StrongDual ℝ E, ∀ u : E, u ∈ Argmaxβ hatP F β s → u = uStar s)
    (s : E) :
    ∇ (fun t : E ↦ Uβ hatP F x0 β ((InnerProductSpace.toDual ℝ E) t)) s =
      uStar ((InnerProductSpace.toDual ℝ E) s) - x0 := by
  simpa using
    (supportFunctionApproximation_hasGradientAt_of_unique_argmax
      hatP F x0 β hcv hct hlc uStar huStar huStar_unique s).gradient

end HilbertBridge
