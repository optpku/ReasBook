/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Extension

/-!
# Extensions of finite fields of every positive degree

Every finite field `F` admits, for each positive natural number `ℓ`, a finite field extension `E`
with an `F`-algebra structure for which `E` has dimension `ℓ` over `F`. Mathlib's
`FiniteField.Extension` provides a concrete carrier of prescribed nonzero degree over a field of a
given prime characteristic; the statement below records the resulting existence assertion for an
arbitrary finite field.
-/

@[expose] public section

namespace FiniteField

universe u

/-- For every finite field `F` and every natural number `ℓ ≥ 1`, there is a finite field `E` with
an `F`-algebra structure such that `Module.finrank F E = ℓ`. -/
theorem exists_finiteExtension_of_finrank (F : Type u) [Field F] [Finite F] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E), Module.finrank F E = ℓ :=
  sorry

end FiniteField
