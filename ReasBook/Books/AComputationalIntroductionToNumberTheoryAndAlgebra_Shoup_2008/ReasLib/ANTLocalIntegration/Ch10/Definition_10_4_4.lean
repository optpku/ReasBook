/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_22
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1_Splits

/-!
# Definition 10.4.4: elementary nontrivial factorizations of `n`

Source (Shoup, §10.4): assuming `n > 1` is not prime, one wants a non-trivial factorization of
`n`. Two elementary cases are recorded: if `n` is even, divisibility by `2` already gives one, and
if `n` is a perfect power `n = a ^ b` with `a > 1` and `b > 1`, the base `a` gives one.

The conclusion is stated with the repository's shared split vocabulary `Ch10.splits n d`, and the
perfect-power witness keeps the source's inequalities explicitly. Statements only; proof bodies are
deferred as `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- Definition 10.4.4 (1): if `1 < n` and `n` is even, then `n` has a non-trivial factorization,
namely the divisor `2`. Source: "If `n` is even, then we can certainly do this." -/
theorem splits_of_even {n : ℕ} (hn : 2 < n) (heven : n % 2 = 0) : ∃ d, splits n d :=
  sorry

/-- Definition 10.4.4 (2): if `n = a ^ b` with `a > 1` and `b > 1`, then `n` has a non-trivial
factorization, namely the base `a`. Source: "if `n` is a perfect power - that is, if
`n = a ^ b` for some integers `a > 1` and `b > 1` - we can also obtain a non-trivial
factorization of `n`". -/
theorem splits_of_isPerfectPower {n a b : ℕ} (hn : 1 < n) (ha : 1 < a) (hb : 1 < b)
    (h : a ^ b = n) : ∃ d, splits n d :=
  sorry

end Ch10
