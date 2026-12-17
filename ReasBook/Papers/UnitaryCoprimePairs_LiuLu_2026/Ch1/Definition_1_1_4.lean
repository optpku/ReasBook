/-
Authors: Yankun Wang
-/

module
public import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_4_UnitaryGCD
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public section
open Finset
namespace Nat

theorem gcdUnitary_greatest_common {a b d : ℕ} :
    d ∈ unitaryDivisors a ∩ unitaryDivisors b ↔
      IsUnitaryDivisor a d ∧ IsUnitaryDivisor b d := by
  simp only [Finset.mem_inter, mem_unitaryDivisors]

theorem gcdSemi_isGreatest {a b d : ℕ} :
    (d = gcdSemi a b) ↔
      d ∣ a ∧ IsUnitaryDivisor b d ∧ ∀ e, e ∣ a → IsUnitaryDivisor b e → e ≤ d := by
  constructor
  · rintro rfl
    exact ⟨gcdSemi_dvd a b, isUnitaryDivisor_gcdSemi a b,
      fun _ hd hu ↦ le_gcdSemi hd hu⟩
  · rintro ⟨hd, hu, hmax⟩
    exact Nat.le_antisymm (le_gcdSemi hd hu)
      (hmax _ (gcdSemi_dvd a b) (isUnitaryDivisor_gcdSemi a b))

theorem gcdUnitary_symm (a b : ℕ) : gcdUnitary a b = gcdUnitary b a :=
  gcdUnitary_comm a b

/-- Concrete source example, reduced by the finite divisor set. -/
theorem gcdSemi_ten_twelve : gcdSemi 10 12 = 1 := by
  have hdiv := gcdSemi_dvd 10 12
  have hunit := isUnitaryDivisor_gcdSemi 10 12
  have hbound := Nat.le_of_dvd (by decide : 0 < 10) hdiv
  generalize hval : gcdSemi 10 12 = d at *
  interval_cases d <;> norm_num [IsUnitaryDivisor, Nat.Coprime] at *
  rcases hunit with ⟨k, hk⟩
  omega

theorem gcdSemi_twelve_ten : gcdSemi 12 10 = 2 := by
  have hlower : 2 ≤ gcdSemi 12 10 :=
    le_gcdSemi (by decide) ⟨by decide, by decide, by decide⟩
  have hdiv := gcdSemi_dvd 12 10
  have hunit := isUnitaryDivisor_gcdSemi 12 10
  have hbound := Nat.le_of_dvd (by decide : 0 < 12) hdiv
  generalize hval : gcdSemi 12 10 = d at *
  interval_cases d <;> norm_num [IsUnitaryDivisor, Nat.Coprime] at *

theorem gcdSemi_ne_symm : gcdSemi 10 12 ≠ gcdSemi 12 10 := by
  rw [gcdSemi_ten_twelve, gcdSemi_twelve_ten]; decide
end Nat
