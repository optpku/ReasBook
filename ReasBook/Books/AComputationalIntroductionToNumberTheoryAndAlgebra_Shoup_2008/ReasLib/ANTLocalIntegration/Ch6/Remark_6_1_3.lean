/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Basic

/-!
# Remark 6.1.3: integer power laws in a group

Shoup, Theorem 6.4 (§6.1), quoted as the pipeline label Remark 6.1.3. If `G` is a group and
`a b : G`, `k l : ℤ`, then the integer powers (`zpow`) satisfy:

(i) `(a ^ l) ^ k = a ^ (k * l) = (a ^ k) ^ l`, the chain split at its middle term;
(ii) `a ^ (k + l) = a ^ k * a ^ l`;
(iii) `(a * b) ^ k = a ^ k * b ^ k`, the only clause requiring commutativity.

Translation dictionary: the source's `a ^ k` (multiplicative notation for the `k`-fold product)
is Lean's integer power `zpow`. Clause (iii) holds in an abelian group; clauses (i) and (ii) hold
in any group, matching the ambient hypotheses of the mathlib anchors below.
-/

public section

universe u

namespace Ch6

/-- Remark 6.1.3 (1), first equality: `(a ^ l) ^ k = a ^ (k * l)` for integer exponents. -/
theorem remark_6_1_3_pow_zpow {G : Type u} [Group G] (k l : ℤ) (a : G) :
    (a ^ l) ^ k = a ^ (k * l) :=
  sorry

/-- Remark 6.1.3 (1), second equality: `a ^ (k * l) = (a ^ k) ^ l` for integer exponents. -/
theorem remark_6_1_3_zpow_pow {G : Type u} [Group G] (k l : ℤ) (a : G) :
    a ^ (k * l) = (a ^ k) ^ l :=
  sorry

/-- Remark 6.1.3 (1), commuting form: iterated integer powers commute,
`(a ^ l) ^ k = (a ^ k) ^ l`. -/
theorem remark_6_1_3_zpow_comm {G : Type u} [Group G] (k l : ℤ) (a : G) :
    (a ^ l) ^ k = (a ^ k) ^ l :=
  sorry

/-- Remark 6.1.3 (2): integer powers of a fixed element add,
`a ^ (k + l) = a ^ k * a ^ l`. -/
theorem remark_6_1_3_zpow_add {G : Type u} [Group G] (k l : ℤ) (a : G) :
    a ^ (k + l) = a ^ k * a ^ l :=
  sorry

/-- Remark 6.1.3 (3): integer powers of a product factor,
`(a * b) ^ k = a ^ k * b ^ k`, in an abelian group. -/
theorem remark_6_1_3_mul_zpow {G : Type u} [CommGroup G] (k : ℤ) (a b : G) :
    (a * b) ^ k = a ^ k * b ^ k :=
  sorry

/- Canonical mathlib owners of the identities above. -/
#check @zpow_mul
#check @zpow_mul'
#check @zpow_add
#check @mul_zpow

end Ch6
