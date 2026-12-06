/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_4_AbsTrace
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Trace.Basic

/-!
# The absolute trace on the component fields of equal-degree factorization

Source Remark 20.5.4, §20.4.2 of Shoup, *A Computational Introduction to Number Theory and
Algebra*. In the equal-degree factorization setup each component field `Eᵢ = F[X]/(fᵢ)` is an
extension of `ℤ₂` of degree `wk`, and

`M_k(αᵢ) = ∑_{j < wk} αᵢ ^ (2 ^ j) = Tr_{Eᵢ/ℤ₂}(αᵢ)`,

where `M_k = ∑_{j < wk} X ^ (2 ^ j)` is `EdFComplexity.absTracePolynomial` read through the
coefficient map `ℤ₂ → Eᵢ`, and `Tr_{Eᵢ/ℤ₂} = Algebra.trace (ZMod 2) Eᵢ` is the canonical
finite-field trace, which is a surjective `ℤ₂`-linear map. The concrete polynomial is owned by
`Ch20/Remark_20_5_4_AbsTrace.lean`; the statements below specialize mathlib's
`FiniteField.algebraMap_trace_eq_sum_pow` and `Algebra.trace_surjective`.
-/

open Polynomial EdFComplexity

universe u

public section

/-- Remark 20.5.4 (1) (the source trace formula for a component field): for a finite field `E`
with a `ℤ₂`-algebra structure of dimension `wk`, the absolute trace of `α ∈ E` is
`∑_{j < wk} α ^ (2 ^ j)`, i.e. the value of `M_k = EdFComplexity.absTracePolynomial w k` at `α`.
The source's component field `Eᵢ` is a finite field of dimension `wk` over `ℤ₂`, so this is the
identity `M_k(αᵢ) = Tr_{Eᵢ/ℤ₂}(αᵢ)` for its elements. -/
theorem remark_20_5_4_trace_abs {E : Type u} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (w k : ℕ) (hfin : Module.finrank (ZMod 2) E = w * k) (α : E) :
    algebraMap (ZMod 2) E (Algebra.trace (ZMod 2) E α)
      = (absTracePolynomial w k).eval₂ (algebraMap (ZMod 2) E) α :=
  sorry

/-- Remark 20.5.4 (2) (surjectivity of the absolute trace): for the component field `E` of
dimension `wk > 0` over `ℤ₂`, the trace `Tr_{E/ℤ₂} : E → ℤ₂` is a surjective `ℤ₂`-linear map,
i.e. every `c : ZMod 2` is the absolute trace of some element of `E`. -/
theorem remark_20_5_4_trace_surjective {E : Type u} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (w k : ℕ) (hw : 0 < w) (hk : 0 < k)
    (hfin : Module.finrank (ZMod 2) E = w * k) :
    Function.Surjective (Algebra.trace (ZMod 2) E) :=
  sorry

end
