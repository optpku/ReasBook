/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

open scoped Pointwise

namespace Exercise310
variable {n : ℕ}

/-- A fixed translation into a convex set extends from a generating set
to its entire convex hull. -/
theorem translate {S T : Set (Fin n → ℝ)} (hT : Convex ℝ T)
    (r : Fin n → ℝ) (h : ∀ v ∈ S, v + r ∈ T) :
    ∀ v ∈ convexHull ℝ S, v + r ∈ T := by
  have hc : Convex ℝ {v | v + r ∈ T} := by
    intro x hx y hy a b ha hb hab
    have ht := hT (show x + r ∈ T from hx) (show y + r ∈ T from hy) ha hb hab
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at ht
    exact ht
  exact fun _ hv => convexHull_min (fun _ hx => h _ hx) hc hv

/-- Exercise 3.10. For the reverse inclusion first fix r in R and
convexify V, then fix v in the resulting hull and convexify R. -/
theorem decompose (V R : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ convexHull ℝ (V + R) ↔
      ∃ v ∈ convexHull ℝ V, ∃ r ∈ convexHull ℝ R, v + r = x := by
  constructor
  · exact fun hx => convexHull_add_subset hx
  · rintro ⟨v,hv,r,hr,rfl⟩
    have hc := convex_convexHull ℝ (V + R)
    rw [add_comm v r]
    refine translate hc v (fun y hy => ?_) r hr
    rw [add_comm y v]
    refine translate hc y (fun u hu => ?_) v hv
    exact subset_convexHull ℝ _ ⟨u,hu,y,hy,rfl⟩

theorem minkowski (V R : Set (Fin n → ℝ)) :
    convexHull ℝ (V + R) = convexHull ℝ V + convexHull ℝ R :=
  Set.ext (decompose V R)

end Exercise310
