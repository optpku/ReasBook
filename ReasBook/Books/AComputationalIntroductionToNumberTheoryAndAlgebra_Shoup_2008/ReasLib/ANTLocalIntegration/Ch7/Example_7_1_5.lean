/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_1_5_DirichletRing
public import Mathlib.Data.Real.Basic

/-!
# Example 7.1.5: the ring of real-valued arithmetic functions

Shoup, §7.1 (printed in the source as "Example 7.6"): the real-valued arithmetic functions, with
pointwise addition and multiplication given by the Dirichlet product of §2.9, form a ring. The
all-zero function is the additive identity, and the function `I` with `I 1 = 1` and `I n = 0` for
`n > 1` is the multiplicative identity.

The carrier is `Shoup.ArithmeticFunction ℝ`, i.e. functions on the positive integers. The
operations and ring structure are the canonical instances of
`Ch7.Example_7_1_5_DirichletRing`; the entries below record the source-facing statements.
-/

public section

namespace Shoup

namespace ArithmeticFunction

/-- Example 7.1.5: the real-valued arithmetic functions `Shoup.ArithmeticFunction ℝ`, with
pointwise addition and the Dirichlet product as multiplication, form a commutative ring. The ring
structure is the canonical instance `Shoup.ArithmeticFunction.instCommRing` specialized at `ℝ`. -/
@[reducible] noncomputable def example_7_1_5 : CommRing (Shoup.ArithmeticFunction ℝ) :=
  inferInstance

/-- Example 7.1.5 (1): addition of real-valued arithmetic functions is pointwise,
`(f + g) n = f n + g n` for every positive integer `n`. -/
theorem example_7_1_5_add (f g : Shoup.ArithmeticFunction ℝ)
    (n : {n : ℕ // 0 < n}) :
    (f + g) n = f n + g n :=
  sorry

/-- Example 7.1.5 (2): multiplication of real-valued arithmetic functions is the Dirichlet product
of §2.9, `(f * g) n = ∑ d ∈ n.1.divisors, f d * g (n.1 / d)`, for every positive integer `n`. -/
theorem example_7_1_5_mul (f g : Shoup.ArithmeticFunction ℝ)
    (n : {n : ℕ // 0 < n}) :
    (f * g) n =
      ∑ d ∈ n.1.divisors,
        if hd : d ∈ n.1.divisors then
          f ⟨d, Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 n.2⟩ *
            g ⟨n.1 / d,
              Nat.div_pos (Nat.le_of_dvd n.2 (Nat.mem_divisors.mp hd).1)
                (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 n.2)⟩
        else 0 :=
  sorry

/-- Example 7.1.5 (3): the all-zero function is zero at every positive index,
`(0 : Shoup.ArithmeticFunction ℝ) n = 0`; it is the additive identity of the ring. -/
theorem example_7_1_5_zero (n : {n : ℕ // 0 < n}) :
    (0 : Shoup.ArithmeticFunction ℝ) n = 0 :=
  sorry

/-- Example 7.1.5 (4): the special function `I` has `I 1 = 1` and `I n = 0` for `n > 1`, i.e.
`(1 : Shoup.ArithmeticFunction ℝ) n = if n.1 = 1 then 1 else 0`; it is the multiplicative identity
of the ring. -/
theorem example_7_1_5_one (n : {n : ℕ // 0 < n}) :
    (1 : Shoup.ArithmeticFunction ℝ) n = if n.1 = 1 then 1 else 0 :=
  sorry

end ArithmeticFunction

end Shoup

end
