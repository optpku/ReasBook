/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Proposition 19.2.3: powers of the Frobenius map

For a finite field `F` of cardinality `q` and a finite extension `E` of `F`, the
`q`-power Frobenius map is the `F`-algebra automorphism `σ` of `E` given by `x ↦ x ^ q`.
Every power `σ ^ i` (`i : ℤ`) is again an `F`-algebra automorphism, acting for `i ≥ 0` by
`x ↦ x ^ (q ^ i)`. If `E` has degree `ℓ` over `F`, then `σ ^ ℓ = 1`, and more generally
`σ ^ i = σ ^ j` exactly when `i ≡ j [ZMOD ℓ]`.

The results are stated as thin bridges over Mathlib's canonical owner
`FiniteField.frobeniusAlgEquivOfAlgebraic`.
-/

public section

universe u v

namespace FiniteField

variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]
  [Finite E]

/-- Proposition 19.2.3: for a finite extension `E` of a finite field `F` of degree `ℓ`,
the Frobenius powers satisfy `σ ^ i = σ ^ j` if and only if `i ≡ j` modulo `ℓ`. -/
theorem frobenius_zpow_eq_zpow_iff_modEq {ℓ : ℕ} (hℓ : Module.finrank F E = ℓ) (i j : ℤ) :
    frobeniusAlgEquivOfAlgebraic F E ^ i = frobeniusAlgEquivOfAlgebraic F E ^ j ↔
      i ≡ j [ZMOD (ℓ : ℤ)] :=
  by rw [zpow_eq_zpow_iff_modEq, orderOf_frobeniusAlgEquivOfAlgebraic, hℓ]

/-- Divisibility companion: the Frobenius power `σ ^ i` is the identity if and only if
`ℓ ∣ i`, where `ℓ = Module.finrank F E`. -/
theorem frobenius_zpow_eq_one_iff_dvd {ℓ : ℕ} (hℓ : Module.finrank F E = ℓ) (i : ℤ) :
    frobeniusAlgEquivOfAlgebraic F E ^ i = 1 ↔ (ℓ : ℤ) ∣ i :=
  sorry

/-- The natural `i`-fold iterate of the Frobenius map sends `α` to `α ^ (#F ^ i)`. -/
theorem frobenius_pow_apply (i : ℕ) (x : E) :
    (frobeniusAlgEquivOfAlgebraic F E ^ i) x = x ^ (Fintype.card F ^ i) :=
  sorry

/-- The source's degree statement `σ ^ ℓ = 1`: the `ℓ`-th power of the Frobenius is the
identity when `[E : F] = ℓ`. -/
theorem frobenius_pow_finrank_eq_one {ℓ : ℕ} (hℓ : Module.finrank F E = ℓ) :
    (frobeniusAlgEquivOfAlgebraic F E ^ ℓ : Gal(E/F)) = 1 :=
  sorry

end FiniteField

/-! Proposition 19.2.3 canonical owners: Mathlib already provides the `q`-power
Frobenius `σ` as an `F`-algebra automorphism together with its power formula and order. -/

section canonical_owners

#check @FiniteField.frobeniusAlgEquivOfAlgebraic
#check @FiniteField.coe_frobeniusAlgEquivOfAlgebraic
#check @FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate
#check @FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic

end canonical_owners

end
