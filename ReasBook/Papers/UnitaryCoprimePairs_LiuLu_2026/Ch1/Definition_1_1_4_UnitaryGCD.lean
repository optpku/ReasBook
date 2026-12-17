/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Finset.Max
public import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_3_UnitaryDivisor

public section

open Finset

namespace Nat

/-- Definition 1.1.4: for `a b : ℕ`, the double-star unitary gcd `gcdUnitary a b`, written
`(a, b)_{**}` in the source, is the greatest common unitary divisor of `a` and `b`, i.e. the
greatest element of `unitaryDivisors a ∩ unitaryDivisors b`. -/
noncomputable def gcdUnitary (a b : ℕ) : ℕ :=
  max' (unitaryDivisors a ∩ unitaryDivisors b)
    ⟨1, mem_inter.2 ⟨one_mem_unitaryDivisors a, one_mem_unitaryDivisors b⟩⟩

/-- The set of natural numbers that are unitary divisors of `b` and also divide `a`. -/
noncomputable def semiUnitaryDivisors (a b : ℕ) : Finset ℕ := by
  classical
  exact (unitaryDivisors b).filter fun d ↦ d ∣ a

/-- Membership in `semiUnitaryDivisors a b` is: `d` divides `a` and is a unitary divisor of `b`. -/
theorem mem_semiUnitaryDivisors (a b d : ℕ) :
    d ∈ semiUnitaryDivisors a b ↔ d ∣ a ∧ IsUnitaryDivisor b d := by
  classical
  rw [semiUnitaryDivisors, mem_filter, mem_unitaryDivisors]
  exact and_comm

/-- `1` divides `a` and is a unitary divisor of `b`, because `b / 1 = b` and `1` is coprime to
every natural number; hence `semiUnitaryDivisors a b` is nonempty. -/
theorem one_mem_semiUnitaryDivisors (a b : ℕ) : 1 ∈ semiUnitaryDivisors a b :=
  (mem_semiUnitaryDivisors a b 1).mpr
    ⟨one_dvd a, (mem_unitaryDivisors b 1).mp (one_mem_unitaryDivisors b)⟩

/-- Definition 1.1.4: for `a b : ℕ`, the star semi-unitary gcd `gcdSemi a b`, written
`(a, b)_{*}` in the source, is the greatest integer that is both a divisor of `a` and a unitary
divisor of `b`, i.e. the greatest element of `semiUnitaryDivisors a b`. -/
noncomputable def gcdSemi (a b : ℕ) : ℕ :=
  max' (semiUnitaryDivisors a b) ⟨1, one_mem_semiUnitaryDivisors a b⟩

/-- The unitary gcd is a common unitary divisor. -/
theorem gcdUnitary_mem (a b : ℕ) : gcdUnitary a b ∈ unitaryDivisors a ∩ unitaryDivisors b :=
  max'_mem _ _

/-- The unitary gcd is a unitary divisor of the first argument. -/
theorem gcdUnitary_dvd_left (a b : ℕ) : IsUnitaryDivisor a (gcdUnitary a b) :=
  (mem_unitaryDivisors a _).mp (mem_inter.1 (gcdUnitary_mem a b)).1

/-- The unitary gcd is a unitary divisor of the second argument. -/
theorem gcdUnitary_dvd_right (a b : ℕ) : IsUnitaryDivisor b (gcdUnitary a b) :=
  (mem_unitaryDivisors b _).mp (mem_inter.1 (gcdUnitary_mem a b)).2

/-- The greatest property of the double-star unitary gcd: every common unitary divisor of `a` and
`b` is bounded by `gcdUnitary a b`. -/
theorem le_gcdUnitary {a b d : ℕ} (ha : d ∈ unitaryDivisors a)
    (hb : d ∈ unitaryDivisors b) : d ≤ gcdUnitary a b :=
  Finset.le_max' _ _ (mem_inter.2 ⟨ha, hb⟩)

/-- The double-star unitary gcd is symmetric in its two arguments. -/
theorem gcdUnitary_comm (a b : ℕ) : gcdUnitary a b = gcdUnitary b a := by
  unfold gcdUnitary
  congr 1
  exact Finset.inter_comm _ _

/-- The semi-unitary gcd is an element of `semiUnitaryDivisors a b`. -/
theorem gcdSemi_mem (a b : ℕ) : gcdSemi a b ∈ semiUnitaryDivisors a b :=
  max'_mem _ _

/-- The semi-unitary gcd divides its first argument. -/
theorem gcdSemi_dvd (a b : ℕ) : gcdSemi a b ∣ a :=
  (mem_semiUnitaryDivisors a b _).mp (gcdSemi_mem a b) |>.1

/-- The semi-unitary gcd is a unitary divisor of its second argument. -/
theorem isUnitaryDivisor_gcdSemi (a b : ℕ) : IsUnitaryDivisor b (gcdSemi a b) :=
  (mem_semiUnitaryDivisors a b _).mp (gcdSemi_mem a b) |>.2

/-- The greatest property of the star semi-unitary gcd: every `d` dividing `a` that is a unitary
divisor of `b` is bounded by `gcdSemi a b`. -/
theorem le_gcdSemi {a b d : ℕ} (hdiv : d ∣ a) (hunit : IsUnitaryDivisor b d) :
    d ≤ gcdSemi a b :=
  Finset.le_max' _ _ ((mem_semiUnitaryDivisors a b d).mpr ⟨hdiv, hunit⟩)

/-- The unitary gcd of 1 and any input is 1. -/
@[simp] theorem gcdUnitary_one_left (b : ℕ) : gcdUnitary 1 b = 1 :=
  Nat.eq_one_of_dvd_one (gcdUnitary_dvd_left 1 b).2.1

@[simp] theorem gcdUnitary_one_right (a : ℕ) : gcdUnitary a 1 = 1 := by
  rw [gcdUnitary_comm, gcdUnitary_one_left]

@[simp] theorem gcdUnitary_self (a : ℕ) (ha : a ≠ 0) : gcdUnitary a a = a := by
  exact Nat.le_antisymm
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (gcdUnitary_dvd_left a a).2.1)
    (le_gcdUnitary (self_mem_unitaryDivisors a ha) (self_mem_unitaryDivisors a ha))

end Nat
