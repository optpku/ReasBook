/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Real-valued normalization and point-mass bounds for finite distributions

A probability mass function `p : PMF Ω` on a finite type `Ω` is a bundled function
`p : Ω → ℝ≥0∞` with total mass one. Reading each value through `ENNReal.toReal` produces the
real-valued function `ω ↦ (p ω).toReal`, which takes values in the unit interval `[0, 1]` and whose
sum over the finite sample space `Ω` is exactly `1`.

The same module also records the finite-sum identity obtained by splitting a product of point
masses at one coordinate: summing the product over the values of a distinguished coordinate
factors out the product of the remaining coordinates times the sum of the marginal masses.
-/

open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

/-- For a probability mass function `p` on a finite type `Ω`, the real values `(p ω).toReal`
sum to `1` over `Ω`. -/
theorem sum_toReal_eq_one {Ω : Type u} [Fintype Ω] (p : PMF Ω) :
    ∑ ω, (p ω).toReal = 1 := sorry

/-- Every point mass `(p ω).toReal` of a probability mass function `p` on a finite type `Ω` lies
in the unit interval `[0, 1]`. -/
theorem toReal_apply_mem_Icc {Ω : Type u} [Fintype Ω] (p : PMF Ω) (ω : Ω) :
    (p ω).toReal ∈ Set.Icc (0 : ℝ) 1 := sorry

/-- For a finite index type `ι`, a distinguished index `d`, an assignment `s` and point masses
`f i` on a finite type `S`, summing the product `∏ i, f i (update s d x i)` over all values
`x : S` of the distinguished coordinate equals the product over the remaining indices
`j ∈ univ.erase d`, evaluated at `s`, times the total mass `∑ x, f d x`. -/
theorem sum_prod_update_eq_prod_erase_mul_sum {ι : Type u} {S : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype S] (d : ι) (f : ι → S → ℝ) (s : ι → S) :
    ∑ x : S, ∏ i, f i (Function.update s d x i)
      = (∏ j ∈ Finset.univ.erase d, f j (s j)) * ∑ x : S, f d x := sorry

/-- For a finite index type `ι`, a distinguished index `d`, an assignment `s` and point masses
`f i` on a finite type `S`, if the total mass `∑ x, f d x` at the distinguished coordinate is `1`,
then summing the product `∏ i, f i (update s d x i)` over all values `x : S` of that coordinate
equals the product over the remaining indices `j ∈ univ.erase d`, evaluated at `s`. -/
theorem sum_prod_update_eq_prod_erase {ι : Type u} {S : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype S] (d : ι) (f : ι → S → ℝ) (s : ι → S)
    (hsum : ∑ x : S, f d x = 1) :
    ∑ x : S, ∏ i, f i (Function.update s d x i)
      = ∏ j ∈ Finset.univ.erase d, f j (s j) := sorry

end ProbabilityTheory
