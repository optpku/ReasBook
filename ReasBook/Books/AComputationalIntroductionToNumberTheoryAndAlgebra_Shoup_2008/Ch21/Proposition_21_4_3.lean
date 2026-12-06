/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.BinomialCoefficient
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Proposition 21.4.3 (book: Appendix A2): binomial coefficients and the binomial theorem

Source (Shoup, Appendix A2, keyed as Proposition 21.4.3): the binomial coefficient `n.choose k`
is an integer, and indeed equals the number of subsets of `{1, …, n}` of cardinality `k`; and the
usual binomial theorem holds: for all numbers `a, b` and all positive integers `n`,
`(a + b)^n = ∑_{k=0}^{n} n.choose k * a^{n-k} * b^k`.

The integer-valuedness is automatic because `Nat.choose : ℕ → ℕ → ℕ`, so it is not restated as a
vacuous declaration. The subset-counting clause on the standard `n`-element type `Fin n` is owned by
`Nat.choose_eq_card_finsets_fin`, stated for all natural `n` and `k`. The binomial theorem is
`add_pow`, stated over an arbitrary `CommSemiring` for every `n : ℕ`; mathlib indexes the sum by
the exponent `m` of `x` and writes `x^m * y^(n - m) * n.choose m`, which is the source's
`∑ n.choose k * a^{n-k} * b^k` under the reindexing `k ↦ n - k`.
-/

@[expose] public section

/- Proposition 21.4.3 (1): for natural numbers `n` and `k`, the binomial coefficient `n.choose k`
is the number of `k`-element subsets of `{1, …, n}`, realized on the `n`-element type `Fin n`. -/
#check (Nat.choose_eq_card_finsets_fin :
  ∀ (n k : ℕ), Fintype.card { s : Finset (Fin n) // s.card = k } = Nat.choose n k)

/- Proposition 21.4.3 (2): the binomial theorem, for all `a`, `b` in a commutative semiring and
all `n`, `(a + b)^n = ∑_{k=0}^{n} a^k * b^(n - k) * n.choose k`. -/
#check (add_pow :
  ∀ {R : Type} [CommSemiring R] (x y : R) (n : ℕ),
    (x + y) ^ n = ∑ m ∈ Finset.range (n + 1), x ^ m * y ^ (n - m) * n.choose m)
