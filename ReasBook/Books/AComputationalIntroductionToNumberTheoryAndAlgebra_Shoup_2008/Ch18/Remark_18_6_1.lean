/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Algebra.Basic

/-!
# Remark 18.6.1 (Shoup, §18.6): the algebra of linear transformations

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6). The
paragraph introduces the algebra of linear transformations `L_F(V) = Hom_F(V, V)` as
supporting "bigger picture" material, leaving details as exercises, and notes that it plays
no role in the later material.

The remark introduces no new mathematical object, definition, hypothesis, or proposition:
the object it alludes to is the canonical `Module.End F V`, whose algebra laws are Theorem
18.6.1. This file therefore records only canonical reuse.
-/

public section

/- Remark 18.6.1 (Shoup, §18.6). The endomorphism space is the bundled linear-endomorphism
type `Module.End F V = V →ₗ[F] V`; multiplication is composition, and `Module.End F V`
carries the `F`-algebra structure. No new declaration is introduced. -/
#check Module.End
#check LinearMap.comp
#check LinearMap.comp_apply
#check Module.End.mul_eq_comp
#check Module.End.instAlgebra

end
