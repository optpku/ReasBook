/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Benchmark data in the Sun–Yuan appendix, pp. 637–647

The reported vector is stored separately from any mathematical guarantee.
Some entries have finite-precision data that fail exact feasibility. Only
an Optimal proof asserts global optimality at the reported point.
-/

noncomputable section

namespace SunYuan.TestFunctions

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure Problem (n : ℕ) where
  f : X n → ℝ
  feasible : Set (X n)
  start : X n
  reported : X n

variable {n : ℕ}

namespace Problem

def Optimal (P : Problem n) (v : ℝ) : Prop :=
  P.reported ∈ P.feasible ∧ P.f P.reported = v ∧ IsMinOn P.f P.feasible P.reported

/-- Certified lower bound over the entire feasible set and a feasible upper witness. -/
def Bracket (P : Problem n) (lo hi : ℝ) : Prop :=
  (∀ x ∈ P.feasible, lo ≤ P.f x) ∧ ∃ x ∈ P.feasible, P.f x ≤ hi

theorem Optimal.bracket {P : Problem n} {v : ℝ} (h : P.Optimal v) : P.Bracket v v :=
  ⟨fun _ hx => h.2.1.ge.trans (h.2.2 hx), P.reported, h.1, h.2.1.le⟩

theorem optimal_of_lower (P : Problem n) {v : ℝ} (hx : P.reported ∈ P.feasible)
    (he : P.f P.reported = v) (hl : ∀ x ∈ P.feasible, v ≤ P.f x) :
    P.Optimal v := ⟨hx, he, fun y hy => he.le.trans (hl y hy)⟩

theorem not_optimal {P : Problem n} (h : P.reported ∉ P.feasible) (v : ℝ) : ¬ P.Optimal v :=
  fun hv => h hv.1

end Problem

def unconstrained (f : X n → ℝ) (s z : X n) : Problem n := ⟨f, Set.univ, s, z⟩
def box (n : ℕ) (a b : ℝ) : Set (X n) := {x | ∀ i, a ≤ x i ∧ x i ≤ b}
def fill (n : ℕ) (t : ℝ) : X n := WithLp.toLp 2 fun _ => t

@[simp] theorem fill_apply (t : ℝ) (i : Fin n) : fill n t i = t := rfl

theorem fill_mem_box {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) : fill n t ∈ box n a b :=
  fun _ => ⟨ha,hb⟩

theorem val_five {α : Type*} {m : ℕ} (a : α) (f : Fin (m + 5) → α) :
    Matrix.vecCons a f 5 = f 4 := rfl

theorem val_six {α : Type*} {m : ℕ} (a : α) (f : Fin (m + 6) → α) :
    Matrix.vecCons a f 6 = f 5 := rfl

theorem val_seven {α : Type*} {m : ℕ} (a : α) (f : Fin (m + 7) → α) :
    Matrix.vecCons a f 7 = f 6 := rfl

theorem val_eight {α : Type*} {m : ℕ} (a : α) (f : Fin (m + 8) → α) :
    Matrix.vecCons a f 8 = f 7 := rfl

theorem val_nine {α : Type*} {m : ℕ} (a : α) (f : Fin (m + 9) → α) :
    Matrix.vecCons a f 9 = f 8 := rfl

end SunYuan.TestFunctions
