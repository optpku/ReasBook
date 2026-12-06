/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.FiniteDistribution
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Remark 8.3.3: summing a joint mass over one coordinate

For a finite family of random variables `{X i}_{i ∈ I}` with finite images, a distinguished index
`d` and a fixed assignment `s`, summing the joint mass `∏ i, f i (s i)` over all values `s d ∈ S d`
splits as the product over the remaining indices `j ∈ I \ {d}` times the sum of the marginal mass
`f d`, and equals the product over the remaining indices when that marginal mass sums to `1`.
The reusable identities live in `ReasLib.Probability.FiniteDistribution`.
-/

open scoped BigOperators

/- Remark 8.3.3: summing over the values of the distinguished coordinate `d` factors out the
product over the complementary indices `J = I \ {d}` times the total mass at `d`. -/
#check (ProbabilityTheory.sum_prod_update_eq_prod_erase_mul_sum : ∀ {ι : Type} {S : Type}
  [Fintype ι] [DecidableEq ι] [Fintype S] (d : ι) (f : ι → S → ℝ) (s : ι → S),
  ∑ x : S, ∏ i, f i (Function.update s d x i)
    = (∏ j ∈ Finset.univ.erase d, f j (s j)) * ∑ x : S, f d x)

/- Remark 8.3.3: when the total mass at the distinguished coordinate is `1`, summing over its
values leaves the product over the complementary indices `J = I \ {d}`. -/
#check (ProbabilityTheory.sum_prod_update_eq_prod_erase : ∀ {ι : Type} {S : Type}
  [Fintype ι] [DecidableEq ι] [Fintype S] (d : ι) (f : ι → S → ℝ) (s : ι → S),
  (∑ x : S, f d x = 1) →
  ∑ x : S, ∏ i, f i (Function.update s d x i) = ∏ j ∈ Finset.univ.erase d, f j (s j))

/-- Summing out the `d`th coordinate of a joint product, with possibly different value types. -/
public theorem source_sum_product_eliminate_coordinate {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    (d : ι) (f : ∀ i, S i → ℝ) (s : ∀ i, S i) :
    (∑ x : S d, ∏ i, f i (Function.update s d x i)) =
      (∏ j ∈ Finset.univ.erase d, f j (s j)) * (∑ x : S d, f d x) := by sorry

/-- The last factor disappears when the coordinate weights sum to one. -/
public theorem source_sum_product_eliminate_normalized_coordinate {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    (d : ι) (f : ∀ i, S i → ℝ) (s : ∀ i, S i) (hf : ∑ x : S d, f d x = 1) :
    (∑ x : S d, ∏ i, f i (Function.update s d x i)) =
      ∏ j ∈ Finset.univ.erase d, f j (s j) := by
  rw [source_sum_product_eliminate_coordinate, hf, mul_one]
