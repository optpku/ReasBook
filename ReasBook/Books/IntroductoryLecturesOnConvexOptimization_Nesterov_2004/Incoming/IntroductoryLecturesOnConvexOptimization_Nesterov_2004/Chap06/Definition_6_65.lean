/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_47

universe u

/- Definition 6.65 lies in the chapter's fixed-parameter strong-convexity domain.

The canonical ReasLib module `ReasLib.Analysis.Convex.StrongConvex` provides:
- `S0On` with notation `𝒮^0_σ(Q)`, the set of functions with positive-parameter
  strong convexity on a feasible set, also checked in `Chap03/Definition_3_47`;
- `mem_S0On_iff`, the membership specification expanding the condition to
  `0 < σ ∧ StrongConvexOn Q σ Ψ`;
- `strongConvexOn_iff_quadratic_jensen_bound`, which relates mathlib's core predicate
  `StrongConvexOn` to the textbook segment inequality and is also checked in
  `Chap02/Theorem_2_10`.

Best owner abstraction:
- source-facing: `Ψ ∈ 𝒮^0_σΨ(Q)`;
- core/canonical: `StrongConvexOn Q σΨ Ψ`;
- bridge/view: `mem_S0On_iff` and `strongConvexOn_iff_quadratic_jensen_bound`.

Primitive data:
- the feasible set `Q`;
- the modulus `σΨ`;
- the objective `Ψ`.

Derived API:
- positivity of `σΨ` and the core predicate `StrongConvexOn Q σΨ Ψ`, via `mem_S0On_iff`;
- the quadratic Jensen inequality, via `strongConvexOn_iff_quadratic_jensen_bound`.

Source/core/bridge triage:
- source-facing main entry: `Ψ ∈ 𝒮^0_σΨ(Q)`;
- core/canonical companion: `StrongConvexOn Q σΨ Ψ`;
- bridge/view companions: `mem_S0On_iff` and `strongConvexOn_iff_quadratic_jensen_bound`.

Membership in `𝒮^0_σΨ(Q)` includes the positivity condition `0 < σΨ`. The checks below
identify the set constructor, its membership specification, and the quadratic Jensen
characterization of strong convexity on a convex set.
-/

section

open scoped StrongConvex

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_65.lean
Definition 6.65 gives the chapter's positive fixed-parameter strong-convexity class on `Q`. -/
#check (@_root_.S0On :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
      ℝ → Set E → Set (E → ℝ))

/- The source-facing owner expands to `0 < σΨ ∧ StrongConvexOn Q σΨ Ψ`. -/
#check (@_root_.mem_S0On_iff :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {Q : Set E} {μ : ℝ} {f : E → ℝ},
      f ∈ 𝒮^0_μ(Q) ↔ 0 < μ ∧ StrongConvexOn Q μ f)

/- On a convex set, the core predicate in `mem_S0On_iff` is equivalent to the textbook quadratic
Jensen inequality. -/
#check (_root_.strongConvexOn_iff_quadratic_jensen_bound :
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {μ : ℝ} {Q : Set X} {f : X → ℝ}
    (hQ : Convex ℝ Q),
    StrongConvexOn Q μ f ↔
      ∀ ⦃x y : X⦄ (_ : x ∈ Q) (_ : y ∈ Q) ⦃α : ℝ⦄ (_ : α ∈ Set.Icc (0 : ℝ) 1),
        f (α • x + (1 - α) • y) + α * (1 - α) * (μ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
          α * f x + (1 - α) * f y)

end
