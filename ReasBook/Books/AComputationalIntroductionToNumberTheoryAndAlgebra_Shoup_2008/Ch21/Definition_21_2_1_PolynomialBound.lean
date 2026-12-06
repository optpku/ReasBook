/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Polynomial-in-`len(n)` bounds for the running-time analysis of Algorithm AKS

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 567.




The reusable owner introduced here is the predicate `AKS.IsPolynomialInLen`, the formal meaning of
"bounded by a polynomial in `len(n)`" for a size function `f : ℕ → ℕ`: there are an exponent `k`
and a constant `C` with `f n ≤ C · len(n)^k` for all inputs `n > 1`. The bit length `len(·)` is the
repository convention `len a = Nat.size a`; the numeral exponent is read in `ℝ` to keep the bound a
genuine polynomial estimate rather than an `=O` statement with a hidden constant. This is the
primitive module that the running-time items of Chapter 21 import; it depends only on
`Nat.size` and the `Asymptotics` interface and never becomes a proof obligation itself.
-/

public section

namespace AKS

/-- `AKS.IsPolynomialInLen f`: the size function `f` is bounded by a polynomial in `len(n)`, i.e.
there are an exponent `k : ℕ` and a constant `C : ℝ` with `f n ≤ C · len(n)^k` for every input
`n > 1`. Here `len(n)` is the repository bit-length owner `Nat.size n`.

This is the source's "bounded by a polynomial in `len(n)`" from Section 21.2.1. -/
def IsPolynomialInLen (f : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 < n → (f n : ℝ) ≤ C * (Nat.size n : ℝ) ^ k

/-- Unfolding specification of `AKS.IsPolynomialInLen`: `f` is bounded by a polynomial in `len(n)`
exactly when some exponent `k` and constant `C` satisfy `f n ≤ C · len(n)^k` for all `n > 1`. -/
theorem isPolynomialInLen_iff (f : ℕ → ℕ) :
    IsPolynomialInLen f ↔
      ∃ k : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 < n → (f n : ℝ) ≤ C * (Nat.size n : ℝ) ^ k :=
  sorry

/-- Monotonicity of the polynomial-in-`len(n)` bound: if `f` is bounded by a polynomial in `len(n)`
and `g n ≤ f n` for the inputs `n > 1`, then `g` is bounded by a polynomial in `len(n)` of the same
exponent. This is the transport lemma used to move a polynomial bound from the selected step-2
value `r` onto the algorithm's operation count. -/
theorem isPolynomialInLen_of_le {f g : ℕ → ℕ} (hf : IsPolynomialInLen f)
    (h : ∀ n : ℕ, 1 < n → g n ≤ f n) : IsPolynomialInLen g :=
  sorry

/-- Closure under multiplication by a polynomial factor in `len(n)`: if `f` is bounded by a
polynomial in `len(n)`, then so is `fun n ↦ (f n + len(n)) ^ c` for every fixed exponent `c`. This
is the reusable step turning the source's `(r + len(n))^{O(1)}` estimate into a polynomial-in-`len`
bound once `r` itself is polynomially bounded. -/
theorem isPolynomialInLen_add_size_pow (f : ℕ → ℕ) (hf : IsPolynomialInLen f) (c : ℕ) :
    IsPolynomialInLen fun n ↦ (f n + Nat.size n) ^ c :=
  sorry

end AKS

end
