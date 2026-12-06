/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Theorem_1_1_6
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Data.Real.Basic

/-!
# Exercise 1.1.7: remainders in closed, right-closed, and open intervals

The division-with-remainder property of Theorem 1.1.6 places the remainder in `[x, x + b)`.
This file records the right-closed variant `(x, x + b]`, together with the counterexamples
showing that the closed interval `[x, x + b]` and the open interval `(x, x + b)` do not
carry a general uniqueness statement.
-/

public section

namespace Int

/--
Exercise 1.1.7. Let `a, b : ℤ` with `0 < b`, and let `x : ℝ`. Then there exist unique
`q, r : ℤ` such that `a = b * q + r` and `r ∈ (x, x + b]`.

This extends Theorem 1.1.6 to the right-closed interval of length `b`: uniqueness is
simultaneous for the pair, so any other pair `q', r'` with the same equation and remainder
in `(x, x + b]` has `q' = q` and `r' = r`.

Mathlib owns the interval-reduction operations for this interval as `toIocDiv` and
`toIocMod`; the canonical specification and reassembly lemmas are recorded in the `#check`
block below rather than duplicated.
-/
theorem existsUnique_div_add_mem_Ioc (a b : ℤ) (hb : 0 < b) (x : ℝ) :
    ∃ q r : ℤ,
      a = b * q + r ∧ (((r : ℤ) : ℝ) ∈ Set.Ioc x (x + (b : ℝ)) ∧
        ∀ q' r' : ℤ,
          a = b * q' + r' → (((r' : ℤ) : ℝ) ∈ Set.Ioc x (x + (b : ℝ))) →
            q' = q ∧ r' = r) :=
  sorry

/--
Exercise 1.1.7. For integers `a` and `b` with `0 < b` and a real base `x`, some integer
remainder `r` lies in `(x, x + b]` and satisfies `a = b * q + r` for some integer quotient `q`.
-/
theorem exists_div_add_mem_Ioc (a b : ℤ) (hb : 0 < b) (x : ℝ) :
    ∃ q r : ℤ, a = b * q + r ∧ ((r : ℤ) : ℝ) ∈ Set.Ioc x (x + (b : ℝ)) :=
  sorry

/--
Exercise 1.1.7. The uniqueness clause of Theorem 1.1.6 fails in general for the closed
interval `[x, x + b]`: with `b = 1` and `x = 0`, the closed-interval membership
`r ∈ [0, 1]` admits two integer remainders `0` and `1`.
-/
theorem existsUnique_div_add_mem_Icc_false :
    ¬ ∀ (a b : ℤ) (x : ℝ),
        0 < b →
          ∃ q r : ℤ,
            a = b * q + r ∧ (((r : ℤ) : ℝ) ∈ Set.Icc x (x + (b : ℝ)) ∧
              ∀ q' r' : ℤ,
                a = b * q' + r' → (((r' : ℤ) : ℝ) ∈ Set.Icc x (x + (b : ℝ))) →
                  q' = q ∧ r' = r) :=
  sorry

/--
Exercise 1.1.7. The division-with-remainder claim fails in general for the open interval
`(x, x + b)`: with `a = b = 1` and `x = 0`, the equation `1 = q + r` and the membership
`r ∈ (0, 1)` have no integer solution.
-/
theorem existsUnique_div_add_mem_Ioo_false :
    ¬ ∀ (a b : ℤ) (x : ℝ),
        0 < b →
          ∃ q r : ℤ,
            a = b * q + r ∧ (((r : ℤ) : ℝ) ∈ Set.Ioo x (x + (b : ℝ)) ∧
              ∀ q' r' : ℤ,
                a = b * q' + r' → (((r' : ℤ) : ℝ) ∈ Set.Ioo x (x + (b : ℝ))) →
                  q' = q ∧ r' = r) :=
  sorry

/-
Labeled `#check` block: the canonical right-closed interval-reduction owners used by the
right-closed variant of Theorem 1.1.6.
-/
#check @toIocMod
#check @toIocMod_mem_Ioc
#check @toIocMod_add_toIocDiv_zsmul
#check @toIocMod_eq_iff
#check @toIocDiv_eq_iff

end Int

end
