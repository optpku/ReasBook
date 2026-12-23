/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_2_3

/-!
# The unrestricted auxiliary declaration cannot be inhabited

The three mathematical applications are proved separately by
`powerFunction_uniformConvexOn`, `powerFunction_fderiv_mono_ge_primalNorm_rpow`
and `powerFunction_lower_tangent_ge_primalNorm_rpow`.
-/

universe u

namespace PowerFunction.Original

theorem not_intrinsic_power_function_claim :
    ¬ Nonempty (∀ {α : Sort u}, α) := by
  rintro ⟨h⟩
  exact PEmpty.elim (@h PEmpty.{u})

end PowerFunction.Original
