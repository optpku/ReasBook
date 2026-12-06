/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_5
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The polynomial rough count `R_f(x, y)`

For an integer polynomial `f` and real `x, y ≥ 0`, this module owns the concrete count
`Ch10.polyRoughCount f x y` of positive integers `t ≤ x` such that `|f(t)|` is `y`-rough, i.e. the
cardinality of the `t = i + 1` with `i ∈ Finset.range ⌊x⌋₊` and `Ch10.IsRoughReal y
(f.eval t).natAbs`, i.e. the `⌊x⌋₊` positive integers `t ∈ {1, …, ⌊x⌋₊}`, as in the source's
"`⌊x⌋` positive integers up to `x`". The count genuinely depends on `f`;
it is not the `f`-independent rough count `Ch10.roughNumberCountReal` of `t`.
-/

@[expose] public section

namespace Ch10

open Polynomial

/-- The first `⌊x⌋₊` positive integers `t = i + 1` for `i ∈ Finset.range ⌊x⌋₊`. -/
noncomputable def posUpTo (x : ℝ) : Finset ℕ :=
  (Finset.range ⌊x⌋₊).image fun i : ℕ ↦ i + 1

/-- The positive integers up to `x` are exactly `{1, …, ⌊x⌋₊}`. -/
theorem posUpTo_eq_Icc (x : ℝ) : posUpTo x = Finset.Icc 1 ⌊x⌋₊ :=
  sorry

/-- The polynomial rough count `R_f(x, y)`: Shoup's count of the `⌊x⌋` positive integers `t` up to
`x` whose polynomial value `f(t)` has no prime divisor up to `y`. -/
noncomputable def polyRoughCount (f : ℤ[X]) (x y : ℝ) : ℕ :=
  (posUpTo x |>.filter fun t : ℕ ↦ ∀ p ∈ Nat.primesLE ⌊y⌋₊, ¬ (p : ℤ) ∣ f.eval (t : ℤ)).card

/-- The polynomial rough count is the explicit filtered cardinality of the `⌊x⌋₊` positive
integers `t = i + 1`, `i < ⌊x⌋₊`, whose polynomial value has a `y`-rough absolute value. -/
theorem polyRoughCount_eq (f : ℤ[X]) (x y : ℝ) :
    polyRoughCount f x y =
      (((Finset.range ⌊x⌋₊).image fun i : ℕ ↦ i + 1).filter
        fun t : ℕ ↦ ∀ p ∈ Nat.primesLE ⌊y⌋₊, ¬ (p : ℤ) ∣ f.eval (t : ℤ)).card :=
  sorry

end Ch10
