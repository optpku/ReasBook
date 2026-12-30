/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Cells
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology

namespace CuttingStockProblem.Cells820
open Set
variable {m : ℕ} (p : CuttingStockProblem m)

def point (s : p.Roll) : Axis m → ℝ := fun i => vec p s i

def cloud (s : p.Roll) : Set (Axis m → ℝ) :=
  point p '' {t | group p t = group p s}

theorem finite_cloud (s : p.Roll) : (cloud p s).Finite := by
  have hf : {t | group p t = group p s}.Finite :=
    p.rolls.toFinset.finite_toSet.subset fun t _ => List.mem_toFinset.mpr (p.mem_rolls t)
  exact hf.image _

theorem vertex {s : p.Roll} {x : Axis m → ℝ}
    (hx : x ∈ (convexHull ℝ (cloud p s)).extremePoints ℝ) :
    ∃ t ∈ anchors p, group p t = group p s ∧ point p t = x := by
  obtain ⟨t,ht,rfl⟩ := extremePoints_convexHull_subset hx
  change group p t = group p s at ht
  refine ⟨t,anchor_of_unique p t ?_,ht,rfl⟩
  intro u hu
  obtain ⟨r,h₁,h₂,hr⟩ := mirror p hu
  have he : point p u = point p t := by
    refine (mem_extremePoints_iff_left.mp hx).2 _ (subset_convexHull ℝ _
      (show point p u ∈ cloud p s from ⟨u,h₁.trans ht,rfl⟩)) _
      (subset_convexHull ℝ _ (show point p r ∈ cloud p s from ⟨r,h₂.trans ht,rfl⟩)) ?_
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    have eq : (vec p u i : ℝ) + vec p r i = 2 * vec p t i := by exact_mod_cast hr i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, point]
    linarith
  apply Subtype.ext
  funext i
  have hh : (u.val i : ℝ) = t.val i := congrFun he (some i)
  exact_mod_cast hh

/-- The only real variables are coefficients in this existence proof.
The vertices themselves are legal integral patterns from the finite list. -/
theorem combination (s : p.Roll) :
    ∃ (n : ℕ) (a : Fin n → p.Roll) (w : Fin n → ℝ),
      n ≤ m+2 ∧ (∀ j, a j ∈ anchors p ∧ group p (a j) = group p s) ∧
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ i, ∑ j, w j * vec p (a j) i = (vec p s i : ℝ) := by
  classical
  let X := cloud p s
  let V := (convexHull ℝ X).extremePoints ℝ
  have fin : V.Finite := (finite_cloud p s).subset extremePoints_convexHull_subset
  have eq : convexHull ℝ V = convexHull ℝ X := by
    have h := closure_convexHull_extremePoints ((finite_cloud p s).isCompact_convexHull ℝ)
      (convex_convexHull ℝ X)
    rwa [(fin.isCompact_convexHull ℝ).isClosed.closure_eq] at h
  have hm : point p s ∈ convexHull ℝ V := by
    rw [eq]
    exact subset_convexHull ℝ X ⟨s,rfl,rfl⟩
  let S := Caratheodory.minCardFinsetOfMemConvexHull hm
  have hsub : (S : Set (Axis m → ℝ)) ⊆ V :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hm
  have hc : Fintype.card S ≤ m+2 := by
    have hb := (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hm).card_le_finrank_succ
    have hb' := hb.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Axis,S,Module.finrank_pi] using hb'
  obtain ⟨w,hw,hs,hv⟩ := Finset.mem_convexHull'.mp
    (Caratheodory.mem_minCardFinsetOfMemConvexHull hm)
  let e := (Fintype.equivFin S).symm
  choose a ha hg hp using fun j => vertex p (s := s) (hsub (e j).property)
  refine ⟨_,a,fun j => w (e j),hc,fun j => ⟨ha j,hg j⟩,
    fun j => hw _ (e j).property,?_,?_⟩
  · rw [Equiv.sum_comp e (fun j : S => w j.val), Finset.sum_coe_sort]
    exact hs
  · intro i
    change ∑ j, w (e j).val * point p (a j) i = point p s i
    simp only [hp]
    rw [Equiv.sum_comp e (fun j : S => w j.val * j.val i), Finset.sum_coe_sort S (fun z => w z * z i)]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv i

end CuttingStockProblem.Cells820
