/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_5_Rough
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Definition 10.3.5: `y`-rough integers and the rough count `R(x, y)`

Source (Shoup, §10.3, Definition 10.3.5): for a real number `y ≥ 0`, a positive integer is
*`y`-rough* if it is not divisible by any prime `p` up to `y`. For all real numbers `x ≥ 0` and
`y ≥ 0`, `R(x, y)` is the number of `y`-rough positive integers up to `x`.

The reusable integer predicate `Ch10.IsRough` and the integer-indexed count
`Ch10.roughNumberCount` are owned by the imported foundation module
`Ch10.Definition_10_3_5_Rough`. This file holds the labelled source-facing entry: the real-bound
predicate `Ch10.IsRoughReal y n`, the real-variable count `Ch10.roughNumberCountReal x y` that
realizes `R(x, y)` for real `x ≥ 0`, `y ≥ 0`, and the source's `σ` relation
`σ(m, s) = (R(m, s) - 1) / (m - 1)` expressed through the existing project datum `Ch10.roughCount`.
-/

@[expose] public section

namespace Ch10

/-- Definition 10.3.5: a positive integer `n` is `y`-rough for a real bound `y ≥ 0` if it is not
divisible by any prime `p` with `p ≤ y`. The prime candidates are the primes `p ≤ ⌊y⌋₊` (every
prime bound below `y` lies in this finite list), and the real comparison `(p : ℝ) ≤ y` keeps the
source's non-strict real cutoff, which is not the same as the integer cutoff `⌊y⌋₊`. -/
def IsRoughReal (y : ℝ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p ∈ Nat.primesLE ⌊y⌋₊, Nat.Prime p → (p : ℝ) ≤ y → ¬ p ∣ n

noncomputable instance (y : ℝ) (n : ℕ) : Decidable (IsRoughReal y n) :=
  inferInstanceAs (Decidable (n ≠ 0 ∧
    ∀ p ∈ Nat.primesLE ⌊y⌋₊, Nat.Prime p → (p : ℝ) ≤ y → ¬ p ∣ n))

/-- Characterization of real `y`-roughness: `n` is `y`-rough exactly when it is nonzero and admits
no prime divisor `p` with `(p : ℝ) ≤ y`. -/
theorem IsRoughReal_iff {y : ℝ} {n : ℕ} :
    IsRoughReal y n ↔ n ≠ 0 ∧ ∀ p, Nat.Prime p → (p : ℝ) ≤ y → ¬ p ∣ n :=
  sorry

/-- Real `y`-roughness implies positivity: a `y`-rough integer is nonzero, matching the source's
"positive integer". -/
theorem IsRoughReal_pos {y : ℝ} {n : ℕ} (h : IsRoughReal y n) : n ≠ 0 :=
  h.1

/-- The integer predicate `Ch10.IsRough y` coincides with real roughness at the integer bound
`y`: `IsRough y n ↔ IsRoughReal (y : ℝ) n`. -/
theorem IsRough_iff_isRoughReal (y n : ℕ) : IsRough y n ↔ IsRoughReal (y : ℝ) n :=
  sorry

/-- Definition 10.3.5: Shoup's real-variable rough count `R(x, y)`, the number of `y`-rough positive
integers up to `x`, for real `x ≥ 0` and `y ≥ 0`. It is the explicit cardinality of the nonzero
integers in `[1, ⌊x⌋₊]` that are not divisible by any prime `p ≤ y`; the roughness condition uses
the real bound `y` itself, not its floor. -/
noncomputable def roughNumberCountReal (x y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ IsRoughReal y n).card

/-- Definition 10.3.5 (normal form): the real rough count is the explicit filtered cardinality of
the integers in `[1, ⌊x⌋₊]` satisfying `IsRoughReal y`. -/
theorem roughNumberCountReal_eq (x y : ℝ) :
    roughNumberCountReal x y =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ IsRoughReal y n).card :=
  sorry

/-- Definition 10.3.5 (integer specialization): for an integer roughness bound `y`, the real-bound
count `R(x, y)` agrees with the integer count `Ch10.roughNumberCount ⌊x⌋₊ y`. -/
theorem roughNumberCountReal_eq_of_nat (x : ℝ) (y : ℕ) :
    roughNumberCountReal x y = roughNumberCount ⌊x⌋₊ y :=
  sorry

/-- Definition 10.3.5 (antitonicity of the predicate): raising the real roughness bound can only
remove integers, so `IsRoughReal y' n` implies `IsRoughReal y n` for `y ≤ y'`. -/
theorem IsRoughReal_anti {y y' : ℝ} (h : y ≤ y') {n : ℕ} (hn : IsRoughReal y' n) :
    IsRoughReal y n :=
  sorry

/-- Definition 10.3.5 (monotonicity): the real rough count `R(x, y)` is monotone in the upper bound
`x` and antitone in the roughness bound `y`, so `R(x, y') ≤ R(x', y)` whenever `x ≤ x'` and
`y ≤ y'`. -/
theorem roughNumberCountReal_mono {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    roughNumberCountReal x y' ≤ roughNumberCountReal x' y :=
  sorry

/-- Definition 10.3.5 (1): the `σ` numerator relation: for `m ≥ 2`, the `[2, m]` count satisfies
`Ch10.roughCount m s = R(m, s) - 1`, because `1` is `s`-rough and `R` counts it, while the
`[2, m]` count excludes it. -/
theorem roughCount_eq_roughNumberCountReal_sub_one {m s : ℕ} (hm : 2 ≤ m) :
    Ch10.roughCount m s = roughNumberCountReal m s - 1 :=
  sorry

/-- Definition 10.3.5 (2) (ratio form): for `m ≥ 2`, the `s`-rough probability is
`σ(m, s) = (R(m, s) - 1) / (m - 1) = Ch10.roughCount m s / (m - 1)`, the ratio of the `[2, m]`
rough count to the size of `[2, m]`. -/
theorem roughProbability_eq {m s : ℕ} (hm : 2 ≤ m) :
    ((roughNumberCountReal m s : ℝ) - 1) / ((m : ℝ) - 1) =
      (Ch10.roughCount m s : ℝ) / ((m : ℝ) - 1) :=
  sorry

/-- Definition 10.3.5 (2) (numerator form): for `m ≥ 2`, the `σ` numerator satisfies
`R(m, s) - 1 = Ch10.roughCount m s`, the count over the interval `[2, m]`. -/
theorem roughNumberCountReal_sub_one {m s : ℕ} (hm : 2 ≤ m) :
    (roughNumberCountReal m s : ℝ) - 1 = (Ch10.roughCount m s : ℝ) :=
  sorry

end Ch10
