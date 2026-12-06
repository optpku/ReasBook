/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Basic

/-!
# Notation 6.1.3: multiplicative notation in an abelian group

Shoup, Notation 6.1.3 (§6.1): if an abelian group `G` is written multiplicatively, with `.` as
the group operation, then the identity element is written `1_G` (or just `1` when `G` is clear
from context), the inverse of `a` is `a⁻¹`, the product `a · b` is written `ab`, and the
quotient `a/b` abbreviates `a * b⁻¹`.

Translation: Chapter 6 identifies an abelian group with `AddCommGroup G` and writes it
additively, but this notation item records the multiplicative spelling. Mathlib's
`CommGroup G` supplies exactly this vocabulary: the identity `1 : G`, the inverse `a⁻¹`
(`Inv.inv`), the product `a * b` (`HMul.hMul`), and the quotient `a / b` (`HDiv.hDiv`), the latter
determined by `div_eq_mul_inv : a / b = a * b⁻¹`. Since every clause identifies an existing
canonical notion, this item is a labeled typed `#check`: no new owner, alias, or scoped notation
is introduced (`1`, `*`, `⁻¹`, and `/` already carry the source's meaning).
-/

public section

universe u

/- Notation 6.1.3. If an abelian group `G` is written multiplicatively, the identity element `1`
satisfies `1 * 1 = 1`, the inverse `a⁻¹` of `a` satisfies `a⁻¹ * a = 1` and
`a * a⁻¹ = 1`, the product `ab` abbreviates `a * b`, and the quotient `a / b` abbreviates
`a * b⁻¹`. -/
#check ((∀ (G : Type u) [CommGroup G],
    (1 * (1 : G) = 1) ∧ (∀ a : G, a⁻¹ * a = 1) ∧ (∀ a : G, a * a⁻¹ = 1) ∧
      (∀ a b : G, a / b = a * b⁻¹)) : Prop)

end

public section
namespace Ch6
theorem notation_6_1_3_identity_inverse_division {G : Type u} [CommGroup G]
    (a b : G) :
    a * 1 = a ∧ 1 * a = a ∧ a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 ∧ a / b = a * b⁻¹ :=
  ⟨mul_one a, one_mul a, mul_inv_cancel a, inv_mul_cancel a, div_eq_mul_inv a b⟩
end Ch6
end
