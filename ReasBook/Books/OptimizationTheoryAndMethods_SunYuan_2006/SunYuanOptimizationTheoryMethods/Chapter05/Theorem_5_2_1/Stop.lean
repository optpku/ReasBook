/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_1

/-! # Quadratic termination including a stationary starting point -/

namespace GeneralQuasiNewtonMethod

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
  {A : GeneralQuasiNewtonMethod (quadraticObjective G b c)} {φ : ℕ → ℝ}

/-- In 5.2.1 the number of accepted steps can also be zero. -/
theorem IsBroydenClassMethod.terminates (h : IsBroydenClassMethod A φ) :
    ∃ k ≤ n, A.GeneratedThrough k ∧ A.terminatedAt k := by
  by_cases h₀ : A.terminatedAt 0
  · exact ⟨0,Nat.zero_le _,fun j hj => (Nat.not_lt_zero j hj).elim,h₀⟩
  have ha : A.GeneratedThrough 1 := by
    intro j hj
    rw [show j = 0 by omega]
    exact lt_of_not_ge h₀
  obtain ⟨k,hk,ht⟩ := A.broydenClassMethod_quadraticTermination φ h ha
  exact ⟨k+1,A.broydenClassMethod_terminationBound φ h hk ht,hk,ht⟩

/-- An n-step run has the exact inverse Hessian at the last point.
The zero-dimensional matrix space is a singleton. -/
theorem IsBroydenClassMethod.finalInverse (h : IsBroydenClassMethod A φ)
    (hg : A.GeneratedThrough n) (ht : A.terminatedAt n) : A.matrix n = G⁻¹ := by
  by_cases hn : n = 0
  · subst n
    exact Subsingleton.elim _ _
  exact A.broydenClassMethod_finalInverse φ h (fun j hj => hg j (by omega)) hg ht

end GeneralQuasiNewtonMethod
