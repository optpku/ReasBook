/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Theorem 19.2.2: factorization of `X ^ q - X` over a finite field

The source passage (labeled there as Theorem 19.6) works under the setup fixed
earlier in 19.2: `F` is a finite field of cardinality `q`, and asserts
`X ^ q - X = ∏ a ∈ F, (X - a)` in `F[X]`. The cardinal `q` is the cardinality
`Fintype.card F`, and the product over `a ∈ F` is the product over `Fintype`'s
`Finset.univ`.
-/

universe u

open Polynomial

public section

namespace Ch19

/-- Theorem 19.2.2 (called Theorem 19.6 in the source passage): for a finite
field `F` of cardinality `q = Fintype.card F`, the polynomial `X ^ q - X`
factors as the product of `X - a` over all `a ∈ F`. The source proof compares
`∏ a ∈ F, (X - a)` with `X ^ q - X` via divisibility and equal degrees and
leading coefficients. -/
theorem X_pow_card_sub_X_eq_prod (F : Type u) [Field F] [Fintype F] :
    (X ^ Fintype.card F - X : F[X]) = ∏ a : F, (X - C a) := by
      classical
      have hs : (X ^ Fintype.card F - X : F[X]).Splits := by
        rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
          ← Finset.card_def, Finset.card_univ,
          FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
      have hm : (X ^ Fintype.card F - X : F[X]).Monic := by
        apply Polynomial.monic_X_pow_sub
        rw [Polynomial.degree_X]
        change (↑(1 : ℕ) : WithBot ℕ) < ↑(Fintype.card F)
        exact WithBot.coe_lt_coe.mpr Fintype.one_lt_card
      simpa only [FiniteField.roots_X_pow_card_sub_X, Finset.prod] using
        hs.eq_prod_roots_of_monic hm

-- Canonical mathlib owner of the root multiset of `X ^ Fintype.card F - X`.
#check @FiniteField.roots_X_pow_card_sub_X

end Ch19

end
