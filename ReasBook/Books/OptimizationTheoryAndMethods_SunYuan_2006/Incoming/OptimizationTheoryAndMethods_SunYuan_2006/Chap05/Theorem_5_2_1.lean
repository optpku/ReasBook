/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_1.Stop
import Mathlib.Tactic.Recall

noncomputable section
section
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
namespace GeneralQuasiNewtonMethod
section BroydenClassMethod
variable {G : (Matrix (Fin n) (Fin n) ℝ)} {b : (EuclideanSpace ℝ (Fin n))} {c : ℝ}
local notation "f" => quadraticObjective G b c

-- S-032-L127
recall _root_.GeneralQuasiNewtonMethod.broydenClassMethod_hereditary (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {m : ℕ}
    (hGenerated : A.GeneratedThrough (m + 1)) :
    ∀ ⦃i j : ℕ⦄, i ≤ m → j ≤ i →
      (A.matrix (i + 1)).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j

-- S-032-L138
recall _root_.GeneralQuasiNewtonMethod.broydenClassMethod_conjugateDirections (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {m : ℕ}
    (hGenerated : A.GeneratedThrough (m + 1)) :
    ∀ ⦃i j : ℕ⦄, i ≤ m → j < i →
      dotProduct (broydenStep (E := Point) A i) (G.mulVec (broydenStep (E := Point) A j)) = 0

-- S-032-L148
recall _root_.GeneralQuasiNewtonMethod.broydenClassMethod_quadraticTermination (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    (hStart : A.GeneratedThrough 1) :
    ∃ m : ℕ, A.GeneratedThrough (m + 1) ∧
      A.terminatedAt (m + 1)

-- S-032-L160
recall _root_.GeneralQuasiNewtonMethod.broydenClassMethod_terminationBound (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {m : ℕ}
    (hGenerated : A.GeneratedThrough (m + 1))
    (hTerm : A.terminatedAt (m + 1)) :
    m + 1 ≤ n

-- S-032-L171
recall _root_.GeneralQuasiNewtonMethod.broydenClassMethod_finalInverse (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    (hStart : A.GeneratedThrough 1)
    (hGenerated : A.GeneratedThrough n)
    (hTerm : A.terminatedAt n) :
    A.matrix n = G⁻¹

end BroydenClassMethod
end GeneralQuasiNewtonMethod
end
end

-- A stationary initial point takes zero steps, including in dimension zero.
#check @GeneralQuasiNewtonMethod.IsBroydenClassMethod.terminates
#check @GeneralQuasiNewtonMethod.IsBroydenClassMethod.finalInverse
