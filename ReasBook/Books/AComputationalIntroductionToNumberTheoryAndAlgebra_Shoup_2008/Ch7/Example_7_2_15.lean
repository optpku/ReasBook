/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Complex.Basic

/-!
# Example 7.2.15: the fixed points of complex conjugation are the real numbers

Shoup, Example 7.24 (carried under this item's label `Example 7.2.15`): `ℝ` is a subring of `ℂ`,
and for every `α = a + bi ∈ ℂ` with `a, b ∈ ℝ` one has
`conj α = α ↔ a + bi = a - bi ↔ b = 0`; that is, `conj α = α ↔ α ∈ ℝ`.

No new owner is introduced. The real numbers sit inside `ℂ` through mathlib's ring embedding
`Complex.ofRealHom : ℝ →+* ℂ` (whose range is the real subring), and the fixed-point
characterization of conjugation is owned by `Complex.conj_eq_iff_im` (`conj z = z ↔ z.im = 0`)
and `Complex.conj_eq_iff_real` (`conj z = z ↔ ∃ r : ℝ, z = r`). The coordinate `b` of
`α = a + bi` is `Complex.im α`, and membership "`α ∈ ℝ`" is membership in the range of the
real embedding.
-/

open scoped ComplexConjugate

/-
Example 7.2.15: for every `α = a + bi ∈ ℂ` with `a, b ∈ ℝ`, conjugation fixes `α` if and only
if the imaginary coordinate vanishes, i.e. `b = 0`; equivalently, conjugation fixes `α` if and
only if `α` lies in the image of `ℝ`. The real numbers form the subring
`Complex.ofRealHom.range`, and conjugation is the identity on the real numbers.
-/
#check (Complex.conj_eq_iff_im : ∀ {z : ℂ}, conj z = z ↔ z.im = 0)
#check (Complex.conj_eq_iff_real : ∀ {z : ℂ}, conj z = z ↔ ∃ r : ℝ, z = (r : ℂ))
#check (Complex.ofRealHom : ℝ →+* ℂ)
#check (Complex.conj_ofReal : ∀ r : ℝ, conj (r : ℂ) = r)
