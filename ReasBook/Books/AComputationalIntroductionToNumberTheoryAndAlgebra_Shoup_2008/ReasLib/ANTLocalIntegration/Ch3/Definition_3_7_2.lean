/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Definition 3.7.2: running time measured in the bit length, not the magnitude

The source's §3.3.5 "Summary" stresses that an efficient algorithm on a large integer must have a
running time bounded by a polynomial in the *bit length* `ℓ` of its input `n`, and not by a
polynomial in the input *magnitude* `n`. An algorithm taking time `O (ℓ^2)` on an `ℓ`-bit input
easily handles `1000`-bit inputs in a fraction of a second, whereas one taking time `O (n^{1/2})`
needs roughly `2 ^ 500` steps on a `1000`-bit input.

The paragraph introduces no new mathematical object. Its vocabulary is already owned by earlier
items of the chapter: the bit length is `Int.bitLength` and the `ℓ`-bit reading is `Int.IsBitLength`
(Definition 3.7.1), the polynomial-time growth class is `Ch3.IsPolynomialTime` (Remark 3.3.5), the
running-time carrier `ℕ → ℕ` is the RAM uniform cost model's `Machine.RAM.unitCost`
(Remark 3.3.1), and the asymptotic estimate `O` is mathlib's `Asymptotics.IsBigOWith` /
`Asymptotics.IsBigO`. This item therefore reuses those owners and adds only thin source-facing
bridges: the positive `O (ℓ^2)`-in-bit-length clause, and the negative contrast saying that a
super-polynomial time cannot be a bound in the bit length.
-/

open Filter Asymptotics

namespace Ch3

public section

/-- Definition 3.7.2 (1): the source's positive clause — a computation of an `ℓ`-bit input `n` whose
running time is `O (ℓ^2)` in the bit length `ℓ = Int.bitLength n` has a uniform bound
`time n ≤ C * (bitLength n) ^ 2` in the input's bit length rather than its magnitude. Formalized
through the canonical `Asymptotics.IsBigOWith` owner with an explicit constant `C`, on the chapter's
running-time carrier `ℕ → ℕ` (for the RAM model `Machine.RAM.unitCost M`). -/
theorem bitLengthTimeLe (f : ℕ → ℕ) (C : ℝ)
    (hbound : ∀ ℓ : ℕ, 0 < ℓ → (f ℓ : ℝ) ≤ C * (ℓ : ℝ)^2) :
    IsBigOWith C atTop (fun n : ℤ ↦ ((f (Int.bitLength n) : ℕ) : ℝ))
      (fun n : ℤ ↦ ((Int.bitLength n : ℕ) : ℝ) ^ 2) :=
  sorry

/-- Definition 3.7.2 (2): the source's contrast clause — a running time growing faster than any
polynomial in the bit length, such as the source's `O (n^{1/2})` in the input *magnitude*, is not
merely larger than a bit-length bound: it fails to be bounded by a polynomial in the bit length at
all, so `time n` is not `O (1)` in `ℓ`. Formalized negatively as the non-bound
`¬ (fun n ↦ time (Int.bitLength n)) =O[atTop] (fun _ ↦ 1)`, matching the source's "not effective"
reading; a super-polynomial witness family is supplied as explicit non-`Prop` data. -/
theorem not_isBigO_bitLength_const_of_superpoly (g : ℕ → ℕ)
    (hg : ∀ a b c : ℕ, ∃ n : ℕ, a * n ^ b + c < g n) :
    ¬ (fun n : ℤ ↦ ((g (Int.bitLength n) : ℕ) : ℝ)) =O[atTop] (fun _ : ℤ ↦ (1 : ℝ)) :=
  sorry

/-- Definition 3.7.2 (3): the source's phrase "bounded by a polynomial in the bit lengths" read on
a running-time function `f : ℕ → ℕ` (for the RAM model `Machine.RAM.unitCost M`): the time
`f (Int.bitLength n)` on an input `n` is at most `a * (bitLength n) ^ b + c` for some `a`, `b`,
`c`, i.e. `f` composed with the bit length is `Ch3.IsPolynomialTime` as a function of `ℓ`. This is
the constant-polynomial family `Ch3.IsPolynomialTime` of Remark 3.3.5, but with the input size
measured by the bit length `Int.bitLength n` instead of the magnitude `n`; the source's degree-`2`
instance `O (ℓ^2)` is the case `b = 2`. -/
theorem bitLengthTimePolynomial_iff (f : ℕ → ℕ) :
    IsPolynomialTime f ↔ ∃ a b c : ℕ, ∀ n : ℤ,
      f (Int.bitLength n) ≤ a * (Int.bitLength n) ^ b + c :=
  sorry

end

end Ch3

/-! The source's vocabulary in its existing canonical owners: the bit length `len (a)` and the
`ℓ`-bit integer reading (Definition 3.7.1), the polynomial-time class (Remark 3.3.5), the RAM
uniform running-time carrier (Remark 3.3.1), and mathlib's `O`-owners. -/
#check Int.bitLength
#check Int.IsBitLength
#check Ch3.IsPolynomialTime
#check Machine.RAM.unitCost
#check Asymptotics.IsBigOWith
#check Asymptotics.IsBigO
#check Asymptotics.isBigOWith_iff
