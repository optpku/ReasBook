/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_2
import ReasLib.Analysis.Calculus.ContDiff.Lipschitz
import ReasLib.Analysis.Calculus.ClarkeDifferential.ContDiff
import ReasLib.Analysis.Calculus.ClarkeDifferential.Gradient

noncomputable section

open scoped ClarkeDirectionalDerivative ClarkeDifferential

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check @_root_.ContDiffAt.locallyLipschitzAt

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Domain sampling:
- primary domain: Clarke differentials of smooth real-valued maps on normed spaces
- source-facing layer in this file: the smooth-function singleton formula for `(∂ᶜ f) x`
- core/canonical owner: `clarkeDifferential`, surfaced by the notation `(∂ᶜ f) x`
- primitive data: only `f` and `x`; smoothness supplies the local Lipschitz input theorem-wise
- sampled project declarations: `clarkeDifferential`, `mem_clarkeDifferential_iff`,
  `ContDiffAt.locallyLipschitzAt`
- sampled mathlib differential bridge: `HasGradientAt.hasFDerivAt`,
  `ContDiffAt.differentiableAt_one`
- bridge/view retained below: on complete inner product spaces, `fderiv ℝ f x` identifies with
  `toDual ℝ E (gradient f x)` by Fréchet-Riesz
-/

#check @_root_.clarkeDifferential_eq_singleton_fderiv_of_contDiffAt

#check @_root_.clarkeDifferential_eq_singleton_fderiv_of_contDiff

#check @_root_.mem_clarkeDifferential_iff_eq_fderiv_of_contDiffAt

#check @_root_.mem_clarkeDifferential_iff_eq_fderiv_of_contDiff

end

section

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

#check @_root_.clarkeDifferential_eq_singleton_gradient_of_contDiffAt

#check @_root_.clarkeDifferential_eq_singleton_gradient_of_contDiff

#check @_root_.mem_clarkeDifferential_iff_eq_gradient_of_contDiffAt

#check @_root_.mem_clarkeDifferential_iff_eq_gradient_of_contDiff

#print axioms ContDiffAt.locallyLipschitzAt
#print axioms clarkeDifferential_eq_singleton_fderiv_of_contDiffAt
#print axioms clarkeDifferential_eq_singleton_fderiv_of_contDiff
#print axioms clarkeDifferential_eq_singleton_gradient_of_contDiffAt
#print axioms clarkeDifferential_eq_singleton_gradient_of_contDiff

end
