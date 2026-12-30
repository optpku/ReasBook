/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

namespace Exercise39

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exercise 3.9. Test the two endpoints in each member of the family.
The index sort may be infinite or empty. -/
theorem intersection {ι : Sort*} (C : ι → Set V) (hc : ∀ i, Convex ℝ (C i)) :
    Convex ℝ (⋂ i, C i) := by
  intro x hx y hy a b ha hb hab
  exact Set.mem_iInter.mpr fun i =>
    hc i (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i) ha hb hab

/-- A family given as a set of sets need not be enumerated. -/
theorem family (C : Set (Set V)) (hc : ∀ S ∈ C, Convex ℝ S) : Convex ℝ (⋂₀ C) := by
  rw [Set.sInter_eq_iInter]
  exact intersection _ (fun S => hc S S.property)

end Exercise39
