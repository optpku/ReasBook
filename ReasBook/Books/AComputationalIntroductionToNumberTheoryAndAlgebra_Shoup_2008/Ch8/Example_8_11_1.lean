/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_11_1_Geometric

/-!
# Example 8.11.1: the number of fair tosses through the first head

Example 8.11.1. The source models the total number `k` of fair coin tosses up to and including the
first head as a discrete probability distribution `P` on the positive integers with `P k = 2⁻ᵏ`,
and checks that indeed `∑_{k = 1}^{∞} 2⁻ᵏ = 1`, as required.

This item is canonical reuse of the bundled law `ProbabilityTheory.PositiveFirstHead : PMF ℕ+`
together with its point-mass and normalization companions, all owned by the directly importable
module `Ch8.Example_8_11_1_Geometric`:

* `PositiveFirstHead_apply` is the `ℝ≥0∞` mass formula `P k = 2⁻ᵏ`;
* `PositiveFirstHead_apply_real` is the source real mass `2⁻ᵏ`;
* `PositiveFirstHead_hasSum` is the `ℝ≥0∞` normalization, and `PositiveFirstHead_hasSum_real` is
  the source series `∑_{k ≥ 1} 2⁻ᵏ = 1` with its convergence.
-/

@[expose] public section

open ProbabilityTheory

/-
Example 8.11.1. The bundled positive-integer law of the toss count through the first head with mass
`2⁻ᵏ`, and the companion mass and normalization statements.
-/
#check @PositiveFirstHead
#check @PositiveFirstHead_apply
#check @PositiveFirstHead_apply_real
#check @PositiveFirstHead_hasSum
#check @PositiveFirstHead_hasSum_real
