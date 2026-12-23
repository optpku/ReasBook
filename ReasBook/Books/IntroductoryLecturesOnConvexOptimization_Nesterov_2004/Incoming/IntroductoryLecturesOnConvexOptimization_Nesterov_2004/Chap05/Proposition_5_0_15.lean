/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_12
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_7
import ReasLib.Analysis.Convex.SelfConcordance.Loewner

open scoped DikinEllipsoidNotation HessianLocalNorm

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_0_15.lean
Proposition 5.0.15 compares the Hessians in Loewner order with the factors `(1 - M_f r)^2`
and `(1 - M_f r)⁻²`. The segment estimate first gives the bounds at the exact displacement
`ρ = ‖y - x‖[f; x]`. Since `ρ < r < 1 / M_f`, the supplied radius gives weaker bounds.
The textbook Dikin condition `y ∈ W(x; r) = {z ∈ dom f : ‖z - x‖_x < r}` is expressed by
`hy : y ∈ dom` together with `hxy : y ∈ W⁰[f; x](r)`. -/
#check (@_root_.ConvexAnalysis.IsSelfConcordantOnWith.hessian_loewner_bounds_of_mem_openDikinEllipsoid :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {Mf : NNReal} {f : E → ℝ},
    _root_.ConvexAnalysis.IsSelfConcordantOnWith dom Mf f →
    ∀ {x y : E} {r : ℝ}, x ∈ dom → y ∈ dom → r < 1 / (Mf : ℝ) →
      y ∈ W⁰[f; x](r) →
      ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) • hessian f x ≤ hessian f y ∧
        hessian f y ≤ ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ • hessian f x)

namespace IsSelfConcordantOnWith

/-- The Hessian comparison at the exact local displacement for the line-derivative formulation
of self-concordance, with both endpoints in the domain and `‖y - x‖[f; x] < r < 1 / M_f`. -/
lemma hessian_loewner_bounds_of_exact_local_radius
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hself : IsSelfConcordantOnWith dom Mf f)
    {x y : E} {r : ℝ} (hx : x ∈ dom) (hy : y ∈ dom) (hr : r < 1 / (Mf : ℝ))
    (hxy : y ∈ W⁰[f; x](r)) :
    ((1 - (Mf : ℝ) * ‖y - x‖[f; x]) ^ (2 : ℕ)) • hessian f x ≤ hessian f y ∧
      hessian f y ≤ ((1 - (Mf : ℝ) * ‖y - x‖[f; x]) ^ (2 : ℕ))⁻¹ • hessian f x :=
  _root_.ConvexAnalysis.IsSelfConcordantOnWith.hessian_loewner_bounds_of_exact_local_radius
    (_root_.IsSelfConcordantOnWith.iff_canonical.mp hself) hx hy hr hxy

/-- The Hessian comparison at a supplied Dikin radius for the line-derivative formulation of
self-concordance, with both endpoints in the domain and `‖y - x‖[f; x] < r < 1 / M_f`. -/
theorem hessian_loewner_bounds_of_mem_openDikinEllipsoid
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hself : IsSelfConcordantOnWith dom Mf f)
    {x y : E} {r : ℝ} (hx : x ∈ dom) (hy : y ∈ dom) (hr : r < 1 / (Mf : ℝ))
    (hxy : y ∈ W⁰[f; x](r)) :
    ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) • hessian f x ≤ hessian f y ∧
      hessian f y ≤ ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ • hessian f x :=
  _root_.ConvexAnalysis.IsSelfConcordantOnWith.hessian_loewner_bounds_of_mem_openDikinEllipsoid
    (_root_.IsSelfConcordantOnWith.iff_canonical.mp hself) hx hy hr hxy

end IsSelfConcordantOnWith
