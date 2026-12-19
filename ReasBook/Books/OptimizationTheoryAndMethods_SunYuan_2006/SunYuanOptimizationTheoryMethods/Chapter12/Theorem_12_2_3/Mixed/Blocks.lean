/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Stage

/-! # The two multiplier blocks and the full column matrix -/

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace MixedWilsonHanPowell

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)
local notation "H" => Matrix (Fin n) (Fin n) ℝ

def QP (p : StandardPenaltyProblem n m) (x : X) (B : H) :=
  p.wilsonHanPowellSubproblem (p.constraintMap x) (gradient p.objective x) (A p x) B

variable {p : StandardPenaltyProblem n m}
    {x d : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {σ : ℝ}

private theorem split {r : ℕ} (h : r ≤ m) (f : Fin m → ℝ) :
    ∑ i, f i = ∑ i : Fin r, f ⟨i.val, lt_of_lt_of_le i.isLt h⟩ +
      ∑ i : Fin (m-r), f ⟨r+i.val, by omega⟩ := by
  let e := finCongr (Nat.add_sub_of_le h)
  have he : ∑ i, f i = ∑ i, f (e i) :=
    (Fintype.sum_equiv e (fun i => f (e i)) f (fun _ => rfl)).symm
  exact he.trans (Fin.sum_univ_add (fun i => f (e i)))

theorem blocks (p : StandardPenaltyProblem n m) (x : X) (B : H) (u : Y) :
    ((A p x).toEuclideanLin u).ofLp =
      (QP p x B).Aeq.transpose.mulVec (p.eqMultiplierBlock u) +
      (QP p x B).Aineq.transpose.mulVec (p.ineqMultiplierBlock u) := by
  funext i
  exact split p.eqCount_le (fun j => A p x i j * u j)

theorem sign_bridge :
    p.SatisfiesKKT (p.constraintMap x) (gradient p.objective x) (A p x) B d (-u) ↔
      (QP p x B).SatisfiesKKT d.ofLp (p.eqMultiplierBlock u) (p.ineqMultiplierBlock u) := by
  have he : -p.eqMultiplierBlock (-u) = p.eqMultiplierBlock u := by
    ext i; simp [StandardPenaltyProblem.eqMultiplierBlock]
  have hi : -p.ineqMultiplierBlock (-u) = p.ineqMultiplierBlock u := by
    ext i; simp [StandardPenaltyProblem.ineqMultiplierBlock]
  unfold StandardPenaltyProblem.SatisfiesKKT
  rw [he,hi]
  rfl

theorem pack :
    (QP p x B).SatisfiesKKT d.ofLp (p.eqMultiplierBlock u) (p.ineqMultiplierBlock u) ↔
      (QP p x B).IsSearchDirection d.ofLp ∧ Stage p x d B u := by
  have hstat : (QP p x B).g + (QP p x B).B.mulVec d.ofLp =
      (QP p x B).Aeq.transpose.mulVec (p.eqMultiplierBlock u) +
        (QP p x B).Aineq.transpose.mulVec (p.ineqMultiplierBlock u) ↔
      gradient p.objective x + B.toEuclideanLin d = (A p x).toEuclideanLin u := by
    rw [← blocks]
    exact ⟨fun h => congrArg (WithLp.toLp 2) h, fun h => congrArg WithLp.ofLp h⟩
  have hc (j : Fin (m-p.eqCount)) :
      (QP p x B).Aineq.mulVec d.ofLp j + (QP p x B).cineq j =
        model p x d ⟨p.eqCount+j.val, by omega⟩ := add_comm _ _
  constructor
  · intro h
    have hfeas := StandardPenaltyProblem.linearizedConstraintValue_mem_feasibleConstraintSet_of_satisfiesKKT
      (sign_bridge.mpr h)
    refine ⟨h.searchDirection, hfeas, hstat.mp h.stationarity, ?_, ?_⟩
    · intro i hi
      let j : Fin (m-p.eqCount) := ⟨i.val-p.eqCount, by omega⟩
      simpa [j, StandardPenaltyProblem.ineqMultiplierBlock, Nat.add_sub_of_le hi] using h.dual_nonneg j
    · intro i hi
      let j : Fin (m-p.eqCount) := ⟨i.val-p.eqCount, by omega⟩
      have hs := h.complementary_slackness j
      rw [hc] at hs
      simpa [j, StandardPenaltyProblem.ineqMultiplierBlock, Nat.add_sub_of_le hi] using hs
  · rintro ⟨hd,h⟩
    refine ⟨hd, hstat.mpr h.station, fun j => h.dual ⟨p.eqCount+j.val,by omega⟩
      (Nat.le_add_right _ _), fun j => ?_⟩
    rw [hc]
    exact h.slack ⟨p.eqCount+j.val,by omega⟩ (Nat.le_add_right _ _)

end MixedWilsonHanPowell
