/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.CubicNewton.Rate

open scoped Gradient

universe u

/- Text 4.2.9 is the subsection heading "Complexity of Non-degenerate Problems", so its primary
domain is the chapter's nondegenerate cubic-Newton complexity theory rather than the bilinear-form
`B`-geometry of `Definition_4_2_9`.

Mandatory domain-style sampling before refinement:
- `conditionNumberOfDegree` in `Definition_4_2_11`, the chapter owner of the conditioning ratio
  `γ[p](f) = σ[p](f) / L[p](f)`;
- `IsFirstOrderNondegenerate` in `Definition_4_2_15`, the source-facing owner for the
  nondegeneracy property itself;
- `CubicNewton.gap_le_geometric`, the linear-rate estimate in this
  subsection;
- `CubicNewton.gap_le_of_iteration_budget`, the iteration-complexity
  bound for the subsection.

Best owner abstraction:
- source-facing: Text 4.2.9 is a subsection-label item announcing the complexity theory for the
  nondegenerate regime;
- core/canonical: the subsection's complexity owner theorem
  `CubicNewton.gap_le_of_iteration_budget`;
- bridge/view: the one-step linear-rate estimate `CubicNewton.gap_le_geometric`, together with
  the conditioning owners `σ[p]`, `L[p]`, and `γ[p]`.

Primitive data:
- no new primitive mathematical data belong to this heading item itself.

Derived API:
- the subsection's canonical complexity theorem from `Text_4_2_10`.

This heading is represented by a declaration check. The previous theorem about a linear-plus-cubic minimizer in
the `B`-induced geometry did not match the textbook semantics of 4.2.9 and duplicated an
unrelated owner layer. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_9.lean:
Text 4.2.9 ("Complexity of Non-degenerate Problems"): the subsection's canonical complexity
surface is the cubic-Newton iteration bound stated in Text 4.2.10. -/
#check (_root_.CubicNewton.gap_le_of_iteration_budget :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : ℕ → E} {xStar : E} {σ₃ L₃ : NNRealˣ}
    (hgap :
      ∀ z : E,
        (3 : ℝ) * Real.sqrt (σ₃ : ℝ) * (f z - f xStar) ≤
          (2 : ℝ) * Real.rpow ‖∇ f z‖ (3 / 2 : ℝ))
    (hdescent :
      ∀ k : ℕ,
        Real.rpow ‖∇ f (x (k + 1))‖ (3 / 2 : ℝ) ≤
          (3 : ℝ) * Real.sqrt (L₃ : ℝ) * (f (x k) - f (x (k + 1))))
    (hinit :
      (3 : ℝ) * (f (x 1) - f xStar) ≤ (L₃ : ℝ) * ‖x 0 - xStar‖ ^ (3 : ℕ))
    {D ε : ℝ}
    (hD : ‖x 0 - xStar‖ ≤ D)
    (hε : 0 < ε)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hk_bound :
      (((2 : ℝ) * Real.sqrt (L₃ : ℝ) + Real.sqrt (σ₃ : ℝ)) *
          Real.log ((((L₃ : ℝ) / 3 : ℝ) * D ^ (3 : ℕ)) / ε) ≤
        (k - 1 : ℝ) * Real.sqrt (σ₃ : ℝ))),
    (f (x k) - f xStar) ≤ ε)
