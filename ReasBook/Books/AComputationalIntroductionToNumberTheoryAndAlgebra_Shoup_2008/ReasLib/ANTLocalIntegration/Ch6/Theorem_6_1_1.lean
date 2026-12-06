/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs

/-!
# Theorem 6.1.1: uniqueness of identity and inverse in an abelian group

Shoup, Theorem 6.2 (§6.1), stored under label Theorem 6.1.1. If `G` is an abelian group with
operation `⋆`, then (i) `G` contains only one identity element, and (ii) every element of `G` has
only one inverse.

Translation. The article uses `⋆` multiplicatively; the identity is `1` and the inverse of `a` is
`a⁻¹`. The ambient abelian group is mathlib's canonical typeclass `CommGroup G`. Uniqueness is
stated over explicit candidate elements satisfying the two-sided identity/inverse equations of
Definition 6.1.1, rather than over the canonical `1`/`⁻¹` only.
-/

public section

universe u

namespace Ch6

/-- Theorem 6.1.1 (1): if `e` and `e'` are both two-sided identity elements of an abelian group
`G`, namely `a * e = a = e * a` and `a * e' = a = e' * a` for all `a`, then `e = e'`. -/
theorem theorem_6_1_1_identity_unique {G : Type u} [CommGroup G] {e e' : G}
    (he : ∀ a : G, a * e = a) (he' : ∀ a : G, e * a = a)
    (he'' : ∀ a : G, a * e' = a) (he''' : ∀ a : G, e' * a = a) : e = e' :=
  (he'' e).symm.trans (he' e')

/-- Theorem 6.1.1 (2): every element of an abelian group has only one inverse relative to a
two-sided identity `e`, namely `a * e = a = e * a` for all `a`. If `a'` and `a''` both are
inverses of `a` with respect to `e`, that is `a * a' = e = a' * a` and `a * a'' = e = a'' * a`,
then `a' = a''`. -/
theorem theorem_6_1_1_inverse_unique {G : Type u} [CommGroup G] {e : G}
    (he : ∀ a : G, a * e = a) (he' : ∀ a : G, e * a = a) (a a' a'' : G)
    (ha' : a * a' = e) (ha'' : a' * a = e)
    (ha''' : a * a'' = e) (ha'''' : a'' * a = e) : a' = a'' :=
  by
    calc
      a' = a' * e := (he a').symm
      _ = a' * (a * a'') := congrArg (a' * ·) ha'''.symm
      _ = (a' * a) * a'' := (mul_assoc a' a a'').symm
      _ = e * a'' := congrArg (· * a'') ha''
      _ = a'' := he' a''

/-- Bridge for the inverse-uniqueness clause to mathlib's canonical-inverse form: an element
`a'` with `a * a' = 1` is the canonical inverse `a⁻¹` of `a` (the symmetric hypothesis
`a' * a = 1` gives the same conclusion by commutativity). -/
theorem theorem_6_1_1_inverse_eq {G : Type u} [CommGroup G] {a a' : G} (h : a * a' = 1) :
    a' = a⁻¹ :=
  by
    calc
      a' = a⁻¹ * (a * a') := by simp [← mul_assoc]
      _ = a⁻¹ := by simp [h]

end Ch6

end
