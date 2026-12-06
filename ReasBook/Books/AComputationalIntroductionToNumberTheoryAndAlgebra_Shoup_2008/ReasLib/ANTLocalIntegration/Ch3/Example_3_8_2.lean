/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_7_2

/-!
# Example 3.8.2: the Euler square test and the Fermat primality test

The first paragraph tests quadratic residuosity: for an odd prime `p` and a unit
`α ∈ Z_p^* = (ZMod p)ˣ`, Euler's criterion (Theorem 2.21, formalized in `Ch2.Theorem_2_9_4`)
gives `α ∈ (Z_p^*)^2 = ZMod.Units.mthPowers p 2` if and only if `α ^ ((p - 1) / 2) = 1`, and
repeated squaring computes that power. The correctness of the test is the existing project bridge `ZMod.Units.eulerCriterion_sq_iff_pow_div_two_eq_one`, checked below.

The second paragraph observes that for `n > 1` every non-zero residue `α : ZMod n` of a prime
satisfies `α ^ (n - 1) = 1` (Exercise 2.27, formalized as
`ZMod.prime_iff_forall_pow_card_sub_one_eq_one`). The only source-facing consequence that is a
mathematical fact is the soundness of the "composite" halt: a nonzero residue with `α ^ (n - 1) ≠ 1`
certifies that `n` is not prime. It is stated below as `ZMod.fermat_fail_not_prime`.

The Fermat test has a separate unspecified base-selection procedure. The quadratic-residuosity test has the stated cubic cost.
-/

public section

/-! ## Example 3.8.2: testing quadratic residuosity by Euler's criterion -/

#check ZMod.Units.mthPowers
#check ZMod.Units.mem_mthPowers
#check ZMod.Units.eulerCriterion_sq_iff_pow_div_two_eq_one
#check ZMod.euler_criterion_units

namespace ZMod

/-- Example 3.8.2: for `n > 1`, a residue `α : ZMod n` of the source's set `Z_n \ {[0]}` with
`α ^ (n - 1) ≠ 1` certifies that `n` is composite, so the Fermat test's "composite" output is
sound for a nonzero base. Conversely
(Exercise 2.7.2), passing all chosen rounds outputs only "maybe prime", which is not a proof of
primality. -/
theorem fermat_fail_not_prime {n : ℕ} (_hn : 1 < n) {α : ZMod n} (hα : α ≠ 0) (hfail : α ^ (n - 1) ≠ 1) :
    ¬ n.Prime :=
  fun hp ↦ hfail (prime_implies_forall_pow_card_sub_one_eq_one n hp α hα)

end ZMod

namespace Ch3

/-- The Euler-criterion output is a single bit computed using repeated squaring. -/
theorem quadratic_residuosity_cubic :
    ∃ program : ANTLocal.IntRAM.Program, ∃ K C d : ℕ, 0 < K ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ α : (ZMod p)ˣ,
        ANTLocal.IntRAM.ComputesWithin program [(p : ℤ), (α.val.val : ℤ)]
          [if α ^ ((p - 1) / 2) = 1 then 1 else 0]
          ((K : ℝ) * (ANTLocal.IntRAM.bitLength p : ℝ) ^ 3) C d := by
  sorry

end Ch3

/-! ## Example 3.8.2: the prime case of the Fermat test -/

#check ZMod.prime_iff_forall_pow_card_sub_one_eq_one
#check ZMod.prime_implies_forall_pow_card_sub_one_eq_one

end
