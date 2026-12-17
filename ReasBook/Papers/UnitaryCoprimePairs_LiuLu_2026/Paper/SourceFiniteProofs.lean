/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_4
import UnitaryCoprimePairs_LiuLu_2026.Paper.Decidability
import Mathlib.Tactic.IntervalCases

namespace Paper

theorem unitaryDivisors_ten : Nat.unitaryDivisors 10 = {1,2,5,10} := by
  ext d
  rw [Nat.mem_unitaryDivisors]
  by_cases hd : d ≤ 10
  · interval_cases d <;> decide
  · constructor
    · intro h
      exact (hd (Nat.le_of_dvd (by decide) h.2.1)).elim
    · intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> omega

theorem unitaryDivisors_twelve : Nat.unitaryDivisors 12 = {1,3,4,12} := by
  ext d
  rw [Nat.mem_unitaryDivisors]
  by_cases hd : d ≤ 12
  · interval_cases d <;> decide
  · constructor
    · intro h
      exact (hd (Nat.le_of_dvd (by decide) h.2.1)).elim
    · intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> omega

end Paper
