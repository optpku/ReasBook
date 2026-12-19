/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.Taylor

open Set

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The one-dimensional Taylor formula and the little-o estimate in
-- `Convex.taylor_approx_two_segment` give context for the remainder.
-- The segment pullback turns the Hessian estimate into a one-dimensional integral remainder.
-- The pairwise Lipschitz estimate implies the centered estimate by fixing the basepoint.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_23.lean
Chapter01 Theorem 1.2.23 bounds the absolute quadratic Taylor error by
`((γ : ℝ) / 6) * ‖d‖ ^ 3` when the Hessian is `γ`-Lipschitz on the open convex domain.
-/
#check (_root_.ReasLib.abs_quadraticTaylorError_le_of_hessian_lipschitzOn :
  ∀ (D : Set E) (f : E → ℝ) (x d : E) (γ : NNReal),
      IsOpen D → Convex ℝ D → x ∈ D → ContDiffOn ℝ 2 f D →
      LipschitzOnWith γ (fun y ↦ iteratedFDeriv ℝ 2 f y) D → x + d ∈ D →
      |f (x + d) - (f x + fderiv ℝ f x d + (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![d, d])| ≤
        ((γ : ℝ) / 6) * ‖d‖ ^ 3)

/- The centered form assumes Hessian control only relative to the basepoint `x`. -/
#check (_root_.ReasLib.abs_quadraticTaylorError_le_of_hessian_basepoint :
  ∀ (D : Set E) (f : E → ℝ) (x d : E) (γ : NNReal),
      IsOpen D → Convex ℝ D → x ∈ D → ContDiffOn ℝ 2 f D →
      (∀ y ∈ D, ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖) →
      x + d ∈ D →
      |f (x + d) - (f x + fderiv ℝ f x d + (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![d, d])| ≤
        ((γ : ℝ) / 6) * ‖d‖ ^ 3)

variable (D : Set E) (f : E → ℝ) (x d : E)

-- The segment from `x` to `x + d` stays in the convex domain.
example (hD_convex : Convex ℝ D) (hx : x ∈ D) (hxd : x + d ∈ D) :
    ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x (x + d) t ∈ D :=
  fun _ ht ↦ hD_convex.lineMap_mem hx hxd ht

-- The affine parametrization has constant derivative `d`.
example : deriv (AffineMap.lineMap x (x + d) : ℝ → E) = fun _ ↦ d := by
  funext t
  rw [(AffineMap.hasDerivAt_lineMap (a := x) (b := x + d) (x := t)).deriv]
  simp

-- The affine parametrization has vanishing second derivative.
example : iteratedDeriv 2 (AffineMap.lineMap x (x + d) : ℝ → E) = 0 := by
  funext t
  exact iteratedDerivTwoLineMap t

-- The second derivative of the restriction evaluates the Hessian twice on `d`.
example (hD_open : IsOpen D) (hD_convex : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hx : x ∈ D) (hxd : x + d ∈ D) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 (fun s ↦ f (AffineMap.lineMap x (x + d) s)) (Icc (0 : ℝ) 1) t =
        iteratedFDeriv ℝ 2 f (AffineMap.lineMap x (x + d) t) ![d, d] := by
  intro t ht
  simpa using
    AffineMap.iteratedDerivWithin_two_comp_lineMap ht
      (hf.contDiffAt (hD_open.mem_nhds (hD_convex.lineMap_mem hx hxd ht)))

end
