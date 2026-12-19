/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_4

/-!
# Theorem 5.2.4 for two independently given runs

The only coupling of the step choices is a common rule for breaking ties.
The two Broyden parameter sequences may differ at every index.
-/

open BroydenClassParameterIndependence GeneralQuasiNewtonMethod

section

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {A A' : GeneralQuasiNewtonMethod f} {φ φ' : ℕ → ℝ}

local notation "P" => EuclideanSpace ℝ (Fin n)

structure BroydenComparison (A A' : GeneralQuasiNewtonMethod f) (φ φ' : ℕ → ℝ) where
  x_eq : A'.x 0 = A.x 0
  H_eq : A'.matrix 0 = A.matrix 0
  H_pos : (A.matrix 0).PosDef
  first : IsBroydenClassRun A φ
  second : IsBroydenClassRun A' φ'
  admissible : Admissible A φ
  admissible' : Admissible A' φ'
  select : ℕ → P → P → ℝ
  ray : ∀ j x d (c : ℝ), 0 < c → select j x (c • d) • (c • d) = select j x d • d
  choice : ∀ j, A.ε < ‖A.g j‖ → A.α j = select j (A.x j) (A.d j)
  choice' : ∀ j, A'.ε < ‖A'.g j‖ → A'.α j = select j (A'.x j) (A'.d j)

theorem BroydenComparison.step (h : BroydenComparison A A' φ φ') (k : ℕ)
    (hg : A.GeneratedThrough (k + 1)) (hg' : A'.GeneratedThrough (k + 1)) :
    A.x (k + 1) = A'.x (k + 1) ∧
      broydenClassBfgsMatrix A k = broydenClassBfgsMatrix A' k := by
  let run : Bool → GeneralQuasiNewtonMethod f := fun b => cond b A' A
  let params : Bool → ℕ → ℝ := fun b => cond b φ' φ
  refine independent_pair (run := run) (params := params)
    (φ := false) (φ' := true) (x0 := A.x 0) (H0 := A.matrix 0)
    ?_ ?_ ?_ h.ray ?_ ?_ h.H_pos k hg hg'
  · rintro (_|_)
    exact rfl
    exact h.x_eq
  · rintro (_|_)
    exact rfl
    exact h.H_eq
  · rintro (_|_)
    exact h.choice
    exact h.choice'
  · rintro (_|_)
    exact h.first
    exact h.second
  · rintro (_|_)
    exact h.admissible
    exact h.admissible'

theorem broydenClassIterate_independent_of_parameters
    (h : BroydenComparison A A' φ φ') (k : ℕ)
    (hg : A.GeneratedThrough (k + 1)) (hg' : A'.GeneratedThrough (k + 1)) :
    A (k + 1) = A' (k + 1) :=
  (h.step k hg hg').1

theorem broydenClassBfgsMatrix_independent_of_parameters
    (h : BroydenComparison A A' φ φ') (k : ℕ)
    (hg : A.GeneratedThrough (k + 1)) (hg' : A'.GeneratedThrough (k + 1)) :
    bfgsInverseUpdate (A.matrix k) (broydenStep (E := P) A k) (broydenSecant A.g k) =
      bfgsInverseUpdate (A'.matrix k) (broydenStep A' k) (broydenSecant A'.g k) :=
  (h.step k hg hg').2

end
