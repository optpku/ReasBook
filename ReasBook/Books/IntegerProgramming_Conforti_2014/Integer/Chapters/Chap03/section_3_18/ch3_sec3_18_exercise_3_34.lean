/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

/-- Exercise 3.34, with both projections expressed by existential witnesses. -/
theorem first_coordinate_projection_convexHull {n p : ℕ}
    (S : Set ((Fin n → ℝ) × (Fin p → ℝ))) :
    {x | ∃ y, (x,y) ∈ convexHull ℝ S} = convexHull ℝ {x | ∃ y, (x,y) ∈ S} := by
  let f := LinearMap.fst ℝ (Fin n → ℝ) (Fin p → ℝ)
  have proj (T : Set ((Fin n → ℝ) × (Fin p → ℝ))) :
      {x | ∃ y, (x,y) ∈ T} = f '' T := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨(x,y),h,rfl⟩,fun ⟨⟨a,b⟩,h,hx⟩ => by
      change a = x at hx
      exact ⟨b,hx ▸ h⟩⟩
  rw [proj,proj,LinearMap.image_convexHull]
