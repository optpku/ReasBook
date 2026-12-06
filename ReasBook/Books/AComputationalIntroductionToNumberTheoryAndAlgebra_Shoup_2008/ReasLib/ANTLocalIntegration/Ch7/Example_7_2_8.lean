/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_1_5_DirichletRing
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Example 7.2.8: the units of the ring of arithmetic functions

Source (Shoup, Example 7.2.8): for the Dirichlet ring `F` of arithmetic functions from
Example 7.1.5, the group of units is `F* = {f ∈ F : f 1 ≠ 0}`, by Exercise 2.11.8
(source Exercise 2.54).

The reusable owner is the criterion `Shoup.ArithmeticFunction.isUnit_iff_apply_one_ne_zero` on
the source carrier, derived from the zero-extension `toZeroHom` into mathlib's canonical
`ArithmeticFunction` together with `ArithmeticFunction.isUnit_iff_isUnit_apply_one`. The labeled
entry records the real-valued unit set literally; the elementwise specialization makes it usable
as a theorem hypothesis.

Statements only; every proof body is `:= sorry`.
-/

universe u
public section

namespace Shoup

namespace ArithmeticFunction

/-- Unit criterion for the source ring of arithmetic functions: over a field `K`, `f` is a unit
of the Dirichlet ring if and only if `f 1 ≠ 0`. -/
theorem isUnit_iff_apply_one_ne_zero {K : Type u} [Field K]
    (f : Shoup.ArithmeticFunction K) : IsUnit f ↔ f ⟨1, Nat.one_pos⟩ ≠ 0 :=
  sorry

/-- Example 7.2.8: for the ring `F` of real-valued arithmetic functions, the group of units
`F*` consists exactly of those `u ∈ F*` whose underlying function satisfies `f 1 ≠ 0`. -/
theorem example_7_2_8_units_real :
    (Set.univ : Set (Units (Shoup.ArithmeticFunction ℝ))) =
      {u : Units (Shoup.ArithmeticFunction ℝ) |
        (u : Shoup.ArithmeticFunction ℝ) ⟨1, Nat.one_pos⟩ ≠ 0} :=
  sorry

/-- Elementwise form of Example 7.2.8 over `ℝ`: an arithmetic function `f` lies in the real unit
group `F*` if and only if `f 1 ≠ 0`. -/
theorem example_7_2_8_units_real_iff (f : Shoup.ArithmeticFunction ℝ) :
    IsUnit f ↔ f ⟨1, Nat.one_pos⟩ ≠ 0 :=
  sorry

end ArithmeticFunction

end Shoup

end
