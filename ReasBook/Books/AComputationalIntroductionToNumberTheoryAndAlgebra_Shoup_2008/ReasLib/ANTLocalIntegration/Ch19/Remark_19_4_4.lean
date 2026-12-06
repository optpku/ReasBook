/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Remark 19.4.4: the orbit of `α` under `σ` starts repeating

In the §19.4 setting, `F` is a finite field, `E/F` is a finite extension of degree
`ℓ = Module.finrank F E`, and `σ` is the `q`-power Frobenius automorphism of `E` over
`F`. Since `σ^ℓ = id`, the list `α, σ α, σ^[2] α, …` eventually repeats. For the
smallest positive `k` with `σ^[k] α = σ^[i] α` for some `i < k`, one must have `i = 0`;
otherwise applying `σ⁻¹` would exhibit a smaller repetition.

In Lean the index `k` is `Function.minimalPeriod σ α`, and the orbit list starts
repeating because `σ` has finite order `ℓ`. The order-theoretic step is mathlib's
lexicographic-inclusion inequality (`Function.le_of_lt_minimalPeriod_of_iterate_eq`).
-/

public section

universe u v

open Function

/-- Remark 19.4.4. In a finite extension `E/F` of finite fields, let `σ` be the Frobenius
automorphism `FiniteField.frobeniusAlgEquivOfAlgebraic F E` of `E` over `F`, let
`k = minimalPeriod σ α` be positive, and suppose `σ^[k] α = σ^[i] α` with `i < k`. Then
`i = 0`. -/
theorem eq_zero_of_lt_minimalPeriod_of_frobenius_iterate_eq {F : Type u} {E : Type v}
    [Field F] [Fintype F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] [Finite E]
    (α : E) (hk : 0 < minimalPeriod (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E)) α) {i : ℕ}
    (hi : i < minimalPeriod (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E)) α)
    (h : (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[minimalPeriod
            (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E)) α] α =
        (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[i] α) :
    i = 0 :=
  sorry

end
