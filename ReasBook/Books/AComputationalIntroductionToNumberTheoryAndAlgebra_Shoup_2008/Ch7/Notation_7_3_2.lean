/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Notation 7.3.2: a polynomial is written `g`, not `g(X)`

For a polynomial `g ∈ R[X]`, the source writes this simply as `g`, and not as `g(X)`: an
unadorned `g` already denotes the element `Polynomial R` itself, not the value obtained by
substituting the indeterminate `X` into `g`.

The identity-substitution laws record this convention with existing mathlib API:
`Polynomial.aeval_X_left_apply` gives `aeval X g = g` and `Polynomial.comp_X` gives
`g.comp X = g`, while `Polynomial.eval₂_X` describes evaluation of the indeterminate itself.
No alias, notation, or new declaration is introduced.
-/

public section

universe u

-- Notation 7.3.2: the polynomial ring and a polynomial `g` written without `(X)`.
#check @Polynomial
#check @Polynomial.X
-- Notation 7.3.2: substituting the indeterminate returns the polynomial `g` itself.
#check @Polynomial.aeval_X_left_apply
#check @Polynomial.comp_X
-- Notation 7.3.2: evaluating the indeterminate's variable yields the argument.
#check @Polynomial.eval₂_X
