/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_23.Formulation

namespace BrokenLine223
open Set Filter Topology
variable {a b x y z : ℝ} {f : ℝ → ℝ}

/-- Relative continuity forces even a single one-sided limit to agree
with the assigned value. This also treats either endpoint of the box. -/
theorem trace_value (H : PiecewiseLinearOnInterval a b f)
    {s : Set ℝ} (sub : s ⊆ Icc a b) (hx : x ∈ closure s)
    (lim : Tendsto f (𝓝[s] x) (𝓝 y)) : y = f x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h := continuous H x (closure_minimal sub isClosed_Icc hx)
  exact tendsto_nhds_unique lim (h.mono sub)

theorem jump {s t : Set ℝ} (hs : s ⊆ Icc a b) (ht : t ⊆ Icc a b)
    (xs : x ∈ closure s) (xt : x ∈ closure t)
    (left : Tendsto f (𝓝[s] x) (𝓝 y)) (right : Tendsto f (𝓝[t] x) (𝓝 z))
    (ne : y ≠ z) : ¬ Nonempty (PiecewiseLinearOnInterval a b f) := by
  rintro ⟨H⟩
  exact ne ((trace_value H hs xs left).trans (trace_value H ht xt right).symm)

/-- All possible choices of height at the jump are excluded. -/
noncomputable def stair (h x : ℝ) : ℝ := if x < 0 then 0 else if x = 0 then h else 1

theorem no_stair (h : ℝ) : ¬ Nonempty (PiecewiseLinearOnInterval (-1) 1 (stair h)) := by
  rintro ⟨H⟩
  have c := continuous H
  have l : EqOn (stair h) (fun x => 0*x+0) (Ioo (-1) 0) := by
    intro x hx
    simp [stair,hx.2]
  have r : EqOn (stair h) (fun x => 0*x+1) (Ioo 0 1) := by
    intro x hx
    simp [stair,hx.1.not_gt,hx.1.ne']
  have hl := extend (by norm_num : (-1:ℝ) < 0)
    (c.mono (Icc_subset_Icc le_rfl zero_le_one)) l (show (0:ℝ) ∈ Icc (-1) 0 by norm_num)
  have hr := extend (by norm_num : (0:ℝ) < 1)
    (c.mono (Icc_subset_Icc (by norm_num) le_rfl)) r (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  linarith

/-- Failure on the entire box need not preclude a formulation over P:
the same discontinuous objective on the polytope {0} has a formulation. -/
theorem smaller_domain (h : ℝ) :
    let P : Set (Fin 1 → ℝ) := {0}
    P ⊆ Icc (fun _ => -1) (fun _ => 1) ∧
      ¬ Nonempty (PiecewiseLinearOnInterval (-1) 1 (stair h)) ∧
      Nonempty (MixedIntegerLinearFormulation 1 P (separableObjective (fun _ => stair h))) := by
  intro P
  have poly : P.IsPolytope ℝ := ⟨P,finite_singleton _,(convexHull_singleton _).symm⟩
  refine ⟨?_,no_stair h,?_⟩
  · rintro x (rfl : x = 0)
    exact ⟨fun _ => by norm_num,fun _ => by norm_num⟩
  apply separable_piecewise_linear_maximization_has_milp_formulation P 0 0 _ poly
  · simp [P]
  · exact fun _ => point _ _

end BrokenLine223
