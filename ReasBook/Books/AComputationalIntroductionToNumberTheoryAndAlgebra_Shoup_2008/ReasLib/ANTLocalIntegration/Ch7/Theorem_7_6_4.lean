/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Equiv

/-!
# Theorem 7.6.4: the inverse of a ring isomorphism is a ring isomorphism

Shoup, Theorem 7.24 (carried under this item's label `Theorem 7.6.4`): if `ρ` is a ring
isomorphism of `R` with `R'`, then the inverse function `ρ⁻¹` is a ring isomorphism of `R'`
with `R`.

Translation. The source's ring isomorphism is the bundled `R ≃+* R'` (`RingEquiv`, see
`Ch7/Definition_7_6_2.lean`), and its inverse is the canonical symmetry operation
`RingEquiv.symm : (R ≃+* R') → (R' ≃+* R)`. The source's phrase "inverse function" is recorded
by `RingEquiv.invFun_eq_symm`, which identifies the function inverse `EquivLike.inv e` with the
underlying function of `e.symm`; `RingEquiv.coe_toEquiv_symm`, `RingEquiv.apply_symm_apply`, and
`RingEquiv.symm_apply_apply` supply the corresponding two-sided inverse identities.
-/

public section

universe u v

namespace Ch7

/-- Theorem 7.6.4: if `e : R ≃+* R'` is a ring isomorphism of `R` with `R'`, then its inverse is
a ring isomorphism of `R'` with `R`, i.e. there is a ring isomorphism `R' ≃+* R` (witnessed by
`e.symm`). -/
theorem theorem_7_6_4_inverse {R : Type u} {R' : Type v} [NonAssocSemiring R]
    [NonAssocSemiring R'] (e : R ≃+* R') : Nonempty (R' ≃+* R) :=
  sorry

/-- Theorem 7.6.4, inverse-function form: for a ring isomorphism `e : R ≃+* R'`, the inverse
function `ρ⁻¹` of `ρ := e` agrees with the underlying function of the reverse ring isomorphism
`e.symm`, i.e. `EquivLike.inv e = e.symm`. -/
theorem theorem_7_6_4_invFun_eq_symm {R : Type u} {R' : Type v} [NonAssocSemiring R]
    [NonAssocSemiring R'] (e : R ≃+* R') : EquivLike.inv e = e.symm :=
  sorry

end Ch7

-- Canonical mathlib owners reused by Theorem 7.6.4: the reverse ring isomorphism and the
-- inverse-function identities relating it to `ρ⁻¹`.
#check @RingEquiv.symm
#check @RingEquiv.invFun_eq_symm
#check @RingEquiv.coe_toEquiv_symm
#check @RingEquiv.symm_symm
#check @RingEquiv.apply_symm_apply
#check @RingEquiv.symm_apply_apply
#check @Ch7.theorem_7_6_4_inverse
#check @Ch7.theorem_7_6_4_invFun_eq_symm
