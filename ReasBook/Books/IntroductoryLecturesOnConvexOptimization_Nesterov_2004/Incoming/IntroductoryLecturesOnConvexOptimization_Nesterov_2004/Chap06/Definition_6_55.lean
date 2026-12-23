/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.Conjugate.RestrictedDual

noncomputable section

open scoped WithTopConvexAnalysis

universe u

variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/- Definition 6.55 lies in the chapter's `WithTop`-valued convex-analysis domain.

Primary domain:
- restricted duality for `ℝ ∪ {+∞}`-valued functions on a real topological module, organized
  around the effective domain and finite real part of the primal function.

Sampled owner-style declarations:
- `withTopEffectiveDomain` and the notation `dom f` in `Chap03/Definition_3_3`, the chapter owner
  for the finite-value domain of a `WithTop ℝ`-valued function;
- `withTopRealPart` in `Chap03/Definition_3_3`, the chapter owner for the finite real
  representative extended by `0` off the effective domain;
- `withTopRealPart_eq_untop` in `Chap03/Definition_3_3`, the atomic bridge identifying
  `withTopRealPart F x` with the finite value `F x` on `dom F`;
- `mem_withTopEffectiveDomain_iff` in `Chap03/Definition_3_3`, the atomic membership bridge for
  the same owner surface.

Best owner abstraction:
- core/canonical: `dom F` and `withTopRealPart F`;
- source-facing: the restricted dual maximand and restricted dual function below.

Primitive data:
- the feasible set `Q : Set E`;
- the extended-real-valued function `F : E → WithTop ℝ`;
- the feasible base point `xBar : Q ∩ dom F` for the restricted-dual owner;
- the finite-domain base point `xBar : dom F` for the maximand.

Derived API:
- the restricted dual maximand `s (xBar - x) + F(xBar) - F(x)` on finite points of `F`, read
  through `withTopRealPart F`;
- the restricted dual function as the `sSup` over the nonempty finite feasible set
  `Q ∩ dom F`, witnessed by the chosen base point `xBar`;
- the direct evaluation theorem expanding that supremum.

Source/core/bridge triage:
- source-facing: `restrictedDualMaximand` and `restrictedDualFunction`;
- core/canonical: `dom F` and `withTopRealPart F`;
- bridge/view: the evaluation theorem `restrictedDualFunction_apply`.

The shared restricted-duality module uses the effective-domain and finite-real-part API
reexported by Chapter 3. Since the textbook formula reads
`F(xBar) - F(x)`, the source-facing surface below keeps `xBar` and `x` on the finite-value domain
instead of totalizing those terms by the off-domain convention built into `withTopRealPart`. The
restricted-dual owner itself keeps the feasible base-point hypothesis `xBar ∈ Q ∩ dom F`, which
is exactly the data needed to avoid an empty `WithTop ℝ` supremum.
-/

#check (_root_.restrictedDualMaximand :
  ∀ (F : E → WithTop ℝ) (xBar : dom F) (s : StrongDual ℝ E) (x : dom F), ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_55.lean
The restricted dual function takes the supremum of the affine gap over `Q ∩ dom F`.
When the gap attains its maximum, as in the textbook formula, the supremum equals that maximum.
-/
#check (_root_.restrictedDualFunction :
  ∀ (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)), StrongDual ℝ E → WithTop ℝ)

#check (_root_.restrictedDualFunction_apply :
  ∀ (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)) (s : StrongDual ℝ E),
    _root_.restrictedDualFunction Q F xBar s =
      sSup (Set.range fun x : ↥(Q ∩ dom F) ↦
        ((_root_.restrictedDualMaximand F ⟨xBar, xBar.2.2⟩ s ⟨x, x.2.2⟩ : ℝ) : WithTop ℝ)))

end
