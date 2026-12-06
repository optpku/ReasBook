/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Example 16.17.5

"Both `ℤ` and `F[X]` are Euclidean domains. In `ℤ`, we can take the ordinary absolute value function
`|·|` as a size function, and for `F[X]`, the function `deg(·)` will do."

The Euclidean-domain structures themselves are canonical mathlib instances.
The declarations below record their remainder bounds in the source's own size
functions: ordinary absolute value on `ℤ` and polynomial degree on `F[X]`.
-/

public section

universe u

variable {F : Type u} [Field F]

/-- Example 16.17.5 (1): on `ℤ`, taking the ordinary absolute value `|·|` as the
size function, the remainder of division by a nonzero `b` has strictly smaller
size: `|a % b| < |b|`. -/
theorem EuclideanDomain.int_abs_mod_lt (a b : ℤ) (hb : b ≠ 0) :
    |a % b| < |b| := sorry

/-- Example 16.17.5 (2): on `F[X]` for a field `F`, taking `deg(·)` as the size
function, the remainder of division by a nonzero `q` has strictly smaller degree:
`deg(p % q) < deg(q)`. -/
theorem EuclideanDomain.degree_mod_lt (p q : Polynomial F) (hq : q ≠ 0) :
    (p % q).degree < q.degree := sorry

-- The two Euclidean-domain claims of the source, by canonical instance search.
noncomputable example : EuclideanDomain ℤ := inferInstance
noncomputable example : EuclideanDomain (Polynomial F) := inferInstance

#check @EuclideanDomain.div_add_mod
#check @EuclideanDomain.mod_lt
#check @Polynomial.degree_lt_wf

end
