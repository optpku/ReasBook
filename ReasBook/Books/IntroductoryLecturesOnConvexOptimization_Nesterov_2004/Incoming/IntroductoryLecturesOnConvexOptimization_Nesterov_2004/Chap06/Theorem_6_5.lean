/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_35
import ReasLib.Optimization.Duality.SwitchingParameters

section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Theorem_6_5.lean
Theorem 6.5 relates the squared step-size bound at step k to a three-term
inequality at the integer indices k - 1, k, and k + 1.
-/
#check (_root_.ReasLib.Optimization.Duality.switchingStepSize_sq_le_iff :
  ∀ (α : Set.Ici (-1 : ℤ) → 𝕜) (lambda₁ lambda₂ τ : ℕ → 𝕜) (k : ℕ)
    (_ : α ⟨(k : ℤ) - 1, Set.mem_Ici.mpr (by omega)⟩ ≠ 0)
    (_ : lambda₁ k * lambda₂ k =
      α ⟨(k : ℤ), Set.mem_Ici.mpr (by omega)⟩ *
        α ⟨(k : ℤ) - 1, Set.mem_Ici.mpr (by omega)⟩)
    (_ : τ k = 1 - α ⟨(k : ℤ) + 1, Set.mem_Ici.mpr (by omega)⟩ /
      α ⟨(k : ℤ) - 1, Set.mem_Ici.mpr (by omega)⟩),
    τ k ^ (2 : ℕ) ≤
        (α ⟨(k : ℤ) + 1, Set.mem_Ici.mpr (by omega)⟩ /
          α ⟨(k : ℤ) - 1, Set.mem_Ici.mpr (by omega)⟩) * (lambda₁ k * lambda₂ k) ↔
      (α ⟨(k : ℤ) + 1, Set.mem_Ici.mpr (by omega)⟩ -
        α ⟨(k : ℤ) - 1, Set.mem_Ici.mpr (by omega)⟩) ^ (2 : ℕ) ≤
        α ⟨(k : ℤ) + 1, Set.mem_Ici.mpr (by omega)⟩ *
          α ⟨(k : ℤ), Set.mem_Ici.mpr (by omega)⟩ *
          (α ⟨(k : ℤ) - 1, Set.mem_Ici.mpr (by omega)⟩) ^ (2 : ℕ))

end
