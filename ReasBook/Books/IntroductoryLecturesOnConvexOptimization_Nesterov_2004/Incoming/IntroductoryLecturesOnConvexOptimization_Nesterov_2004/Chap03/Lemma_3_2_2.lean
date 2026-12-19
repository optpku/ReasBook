/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_55
import ReasLib.Optimization.BestValue

universe u

section

variable {X : Type u}

/- Lemma 3.2.2 lies in the finite best-value / monotone-modulus domain.

Sampled owner declarations:
- `bestFunctionValueUpTo` and `bestRadiusUpTo` in `Definition_3_55`, the source-facing objective
  and radius owners for finite sampled prefix minima;
- mathlib `Finite.map_iInf_of_monotone`, the finite-infimum transport rule for monotone maps;
- mathlib `iInf_le`, the pointwise lower-bound rule for a finite indexed infimum;
- `bestFunctionValueUpTo_sub_le_pointwiseGrowthFunction_at_bestRadius` in `Lemma_3_26`, the
  direct downstream specialization of the present lemma.

Best owner abstraction:
- core/canonical: the finite infima underlying `bestFunctionValueUpTo` and `bestRadiusUpTo`,
  together with finite-infimum monotonicity;
- bridge/view: the later specialization to pointwise growth functions in `Lemma_3_26`.

Primitive data:
- a sample sequence `xSeq : ℕ → X`;
- a real radius sequence `radii : ℕ → ℝ`;
- a reference point `xStar`;
- a monotone modulus `ω`;
- the pointwise estimates `f (xSeq i) - f xStar ≤ ω (radii i)` on `Fin (k + 1)`.

Derived API:
- the best-value gap bound at the best sampled radius.

Source/core/bridge triage:
- source-facing: Lemma 3.2.2's best sampled gap inequality;
- core/canonical: `bestFunctionValueUpTo`, `bestRadiusUpTo`, and finite-infimum monotonicity;
- bridge/view: `bestFunctionValueUpTo` on the objective side and `bestRadiusUpTo` on the radius
  side;
- bridge/view: downstream specializations where the radius sequence is built from distances or
  localization measures.

The chapter's public owners for finite sampled minima are `bestFunctionValueUpTo` and
`bestRadiusUpTo`, with the raw finite infimum kept as the underlying canonical expression rather
than a separate neutral wrapper. This file keeps the source-facing objective notation on the
left-hand side and the source-facing radius notation on the right-hand side, rather than reusing
the objective-value owner for both roles.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_2_2.lean
Lemma 3.2.2 bounds the best function-value gap through step `k` by the modulus at the best
radius, where `f_k^* = min_{0 ≤ i ≤ k} f(x_i)` and `v_k^* = min_{0 ≤ i ≤ k} v_i`.
This specializes to `ω_f(x^*; v_k^*)` when `ω = ω_f(x^*; ·)`, with `ω` allowed to take the
value `⊤` when the growth profile is unbounded. -/
#check (_root_.bestFunctionValueGapUpTo_le_modulusAtBestRadius :
    ∀ (f : X → ℝ) (ω : ℝ → WithTop ℝ) (hω_mono : Monotone ω)
      (xSeq : ℕ → X) (xStar : X) (radii : ℕ → ℝ) (k : ℕ)
      (hbound : ∀ i : Fin (k + 1), ↑(f (xSeq i) - f xStar) ≤ ω (radii i)),
      ↑(bestFunctionValueUpTo (fun i ↦ f (xSeq i)) k - f xStar) ≤
        ω (bestRadiusUpTo radii k))

end
