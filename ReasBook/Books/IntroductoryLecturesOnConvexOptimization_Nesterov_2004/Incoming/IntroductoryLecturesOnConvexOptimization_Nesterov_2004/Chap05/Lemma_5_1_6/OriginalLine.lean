/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_1_6

open Set
open scoped ConvexAnalysis Gradient WithTopConvexAnalysis

noncomputable section

namespace Nesterov.OriginalLine

/-- The zero function restricted to a proper open ray. -/
def ray (x : ℝ) : WithTop ℝ := if 0 < x then ↑(0 : ℝ) else ⊤

lemma domain : dom ray = Ioi 0 := by
  ext x
  by_cases h : 0 < x <;> simp [ray, h]

lemma part : withTopRealPart ray = fun _ => 0 := by
  funext x
  by_cases h : 0 < x <;> simp [withTopRealPart, ray, h]

lemma sc : IsSelfConcordantOnWith (dom ray) 1 (withTopRealPart ray) := by
  rw [domain, part]
  refine ⟨isOpen_Ioi, contDiffOn_const, convexOn_const _ (convex_Ioi _), ?_⟩
  intro x _ u
  have hn := hessianLocalNorm_nonneg (fun _ : ℝ => (0 : ℝ)) x u
  simp [thirdDirectionalDerivative]
  change |iteratedDeriv 3 (fun _ : ℝ => (0 : ℝ)) 0| ≤ _
  rw [iteratedDeriv_const]
  norm_num
  positivity

/-- A null direction need not stay inside the effective domain without closedness. -/
theorem not_affineLine_mem_dom_of_zeroQuadraticForm :
    ¬ ∀ {f : ℝ → WithTop ℝ} {Mf : NNReal},
      IsSelfConcordantOnWith (dom f) Mf (withTopRealPart f) → 0 < (Mf : ℝ) →
      ∀ {x h : ℝ}, x ∈ dom f →
      inner ℝ h (hessian (withTopRealPart f) x h) = 0 → ∀ τ : ℝ, x + τ • h ∈ dom f := by
  intro H
  have hzero : hessian (withTopRealPart ray) 1 = 0 := by
    rw [part, hessian]
    have hg : gradient (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 :=
      funext fun x => (hasGradientAt_const x (0 : ℝ)).gradient
    rw [hg]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (1 : ℝ)).fderiv
  have he := H sc (by norm_num) (x := 1) (h := 1) (by norm_num [domain])
    (by simp [hzero]) (-1)
  norm_num [domain] at he

end Nesterov.OriginalLine
