/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Trace.Basic

/-!
# The absolute-trace polynomial `M_k` of Shoup's equal-degree factorization

Reusable foundation for `Ch20/Remark_20_5_4.lean` (source Remark 20.5.4, §20.4.2 "Equal degree
factorization").

In Shoup's setup `F` is a finite field with `#F = 2^w`, `f ∈ F[X]` is monic of degree `ℓ = wk` and
`f = f₁ ⋯ f_r` is a product of distinct monic irreducible factors `fᵢ` of degree `k`, with component
fields `Eᵢ = F[X]/(fᵢ)`. The source's `M_k` is the integer polynomial

`M_k = X + X^2 + ⋯ + X^(2^(wk - 1)) = ∑_{j < wk} X^(2^j)`,

which is used as a `ℤ₂`-linear map through its reduction modulo `2`.

This module owns the concrete datum `EdFComplexity.absTracePolynomial w k ∈ (ZMod 2)[X]` together
with its coefficient formula and its evaluation formula in an arbitrary algebra over `ZMod 2`. The
canonical trace is mathlib's `Algebra.trace`; the identity `M_k(α) = Tr_{E/ℤ₂}(α)` is stated in the
source-facing file.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

/-- Remark 20.5.4 (the absolute-trace polynomial `M_k`): the polynomial
`M_k = X + X^2 + ⋯ + X^(2^(wk - 1)) = ∑_{j < wk} X^(2^j)` of the equal-degree factorization setup,
reduced modulo `2` and viewed in `(ZMod 2)[X]`. Its exponents are the first `wk` powers of `2`. -/
noncomputable def absTracePolynomial (w k : ℕ) : (ZMod 2)[X] :=
  ∑ j ∈ Finset.range (w * k), (X : (ZMod 2)[X]) ^ (2 ^ j)

/-- Companion coefficient formula for `absTracePolynomial`: the coefficient of `X ^ m` in `M_k` is
`1` if `m = 2 ^ j` for some `j < wk`, and `0` otherwise. -/
theorem absTracePolynomial_coeff (w k m : ℕ) :
    (absTracePolynomial w k).coeff m
      = if m ∈ (Finset.range (w * k)).image (fun j => 2 ^ j) then 1 else 0 :=
  sorry

/-- Companion evaluation formula for `absTracePolynomial`: for any commutative algebra `A` over
`ZMod 2` and any `α : A`, evaluating `M_k` at `α` gives `∑_{j < wk} α ^ (2 ^ j)`. This is the
concrete content of `M_k(αᵢ)` inside the component field `Eᵢ`. -/
theorem absTracePolynomial_eval₂ {A : Type u} [CommRing A] [Algebra (ZMod 2) A]
    (w k : ℕ) (α : A) :
    (absTracePolynomial w k).eval₂ (algebraMap (ZMod 2) A) α
      = ∑ j ∈ Finset.range (w * k), α ^ (2 ^ j) :=
  sorry

end EdFComplexity

end
