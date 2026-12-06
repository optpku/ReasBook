/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Complex.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Analysis.Complex.Coordinates

/-!
# Example 7.1.4: `ℂ` is a ring and coordinate arithmetic

Shoup, Example 7.5 (carried under this item's label `Example 7.1.4`): the set `ℂ` of complex
numbers under the usual addition and multiplication forms a ring; every `α : ℂ` is uniquely
`α = a + b * I` with `a b : ℝ`; and for `α = a + b * I`, `α' = a' + b' * I` one has
`α + α' = (a + a') + (b + b') * I` and `α * α' = (a * a' - b * b') + (a * b' + a' * b) * I`.

The ring claim is the canonical mathlib `CommRing ℂ` instance. The unique `a + b * I`
presentation and the two coordinate formulas are owned by
`ReasLib/Analysis/Complex/Coordinates.lean`; the checks below record the source-facing
bridge to that owner and to the underlying mathlib coordinate API.

## Example 7.1.4

- (1) `ℂ` is a ring: the canonical `CommRing ℂ` instance
- (2) unique presentation `α = a + b * I`: `ReasLib.Complex.existsUnique_eq_ofReal_add_im_mul_I`
- (3) coordinate addition: `ReasLib.Complex.ofReal_add_im_mul_I_add`
- (4) coordinate multiplication: `ReasLib.Complex.ofReal_add_im_mul_I_mul`
-/

public section

/-
Example 7.1.4: `ℂ` under the usual addition and multiplication is a commutative ring with
unity (clause (1)), and its elements have a unique real-coordinate presentation with the
coordinate addition and multiplication rules (clauses (2)-(4)).
-/
#check (inferInstance : CommRing ℂ)
#check (ReasLib.Complex.existsUnique_eq_ofReal_add_im_mul_I :
  ∀ z : ℂ, ∃! ab : ℝ × ℝ, z = (ab.1 : ℂ) + ab.2 * Complex.I)
#check (ReasLib.Complex.ofReal_add_im_mul_I_add :
  ∀ a b a' b' : ℝ, ((a : ℂ) + b * Complex.I) + ((a' : ℂ) + b' * Complex.I) =
    ((a + a' : ℝ) : ℂ) + (b + b') * Complex.I)
#check (ReasLib.Complex.ofReal_add_im_mul_I_mul :
  ∀ a b a' b' : ℝ, ((a : ℂ) + b * Complex.I) * ((a' : ℂ) + b' * Complex.I) =
    ((a * a' - b * b' : ℝ) : ℂ) + (a * b' + a' * b) * Complex.I)

#check (Complex.re_add_im : ∀ z : ℂ, (z.re : ℂ) + z.im * Complex.I = z)
#check (Complex.mk_eq_add_mul_I : ∀ a b : ℝ, Complex.mk a b = (a : ℂ) + b * Complex.I)
#check (Complex.ext : ∀ {z w : ℂ}, z.re = w.re → z.im = w.im → z = w)
#check (Complex.add_re : ∀ z w : ℂ, (z + w).re = z.re + w.re)
#check (Complex.add_im : ∀ z w : ℂ, (z + w).im = z.im + w.im)
#check (Complex.mul_re : ∀ z w : ℂ, (z * w).re = z.re * w.re - z.im * w.im)
#check (Complex.mul_im : ∀ z w : ℂ, (z * w).im = z.re * w.im + z.im * w.re)

end
