/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_5
public import Mathlib.Data.Int.ModEq

/-!
# Proposition 19.2.4: every Frobenius power has a unique reduced representative

From Theorem 19.2.5 it follows that for a finite extension `E` of degree `ℓ` over a
finite field `F`, every integer power of the `#F`-power Frobenius automorphism `σ` can
be written uniquely as `σ ^ i` with `0 ≤ i < ℓ`.

The main source-facing statement uses the canonical bounded index
`Fin (Module.finrank F E)` for the exponent, matching Mathlib's canonical owner
`FiniteField.frobeniusAlgEquivOfAlgebraic`; the literal range `0, …, ℓ - 1` is recovered
in the `ℓ`-form companion.

The source sentence "The following theorem generalizes Theorem 19.6" is navigational
text introducing the next item; it is not formalized here.
-/

public section

namespace FiniteField

universe u v

variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]
  [FiniteDimensional F E]

/-- Proposition 19.2.4 (1): for a finite extension `E` of positive degree over the finite
field `F`, every power `σ ^ i` (`i : ℤ`) of the Frobenius map
`σ = frobeniusAlgEquivOfAlgebraic F E` can be written uniquely as `σ ^ j` with
`j < Module.finrank F E`. -/
theorem frobenius_zpow_existsUnique (hdeg : 0 < Module.finrank F E) (i : ℤ) :
    ∃! j : Fin (Module.finrank F E),
      frobeniusAlgEquivOfAlgebraic F E ^ i = frobeniusAlgEquivOfAlgebraic F E ^ (j : ℤ) :=
  sorry

/-- Proposition 19.2.4 (2): literal degree range. For `0 < ℓ = Module.finrank F E`, every power
`σ ^ i` of the Frobenius map can be written uniquely as `σ ^ j` for a natural number
`j` with `j < ℓ`, i.e. uniquely for `j = 0, …, ℓ - 1`. -/
theorem frobenius_zpow_existsUnique_lt_finrank {ℓ : ℕ} (hℓpos : 0 < ℓ)
    (hℓ : Module.finrank F E = ℓ) (i : ℤ) :
    ∃! j : ℕ, j < ℓ ∧
      frobeniusAlgEquivOfAlgebraic F E ^ i = frobeniusAlgEquivOfAlgebraic F E ^ (j : ℤ) :=
  sorry

end FiniteField

end
