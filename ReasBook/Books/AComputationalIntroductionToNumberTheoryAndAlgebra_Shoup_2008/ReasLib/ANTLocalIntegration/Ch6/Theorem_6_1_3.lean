/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Basic

/-!
# Theorem 6.1.3: integer multiples in an abelian group

Shoup, Theorem 6.4 (§6.1), stored under the pipeline label Theorem 6.1.3. If `G` is an abelian
group and `a b : G`, `k l : ℤ`, then the integer multiples satisfy:

(i) `k • (l • a) = (k * l) • a = l • (k • a)`, the chain split at its middle term;
(ii) `(k + l) • a = k • a + l • a`;
(iii) `k • (a + b) = k • a + k • b`.

Translation dictionary: the source's `k a` (the `k`-fold sum of `a`) is Lean's integer scalar
action `k • a`, the canonical `SMul ℤ G` supplied by `AddCommGroup G`. Clauses (ii) and (iii) are
exactly mathlib's `add_zsmul` and `zsmul_add`; clause (i) records the remaining equalities in
additive form (`mul_zsmul`, `mul_zsmul'`, `zsmul_comm` are the multiplicative-shaped anchors).
-/

public section

universe u

namespace Ch6

/-- Theorem 6.1.3 (i), first equality: iterated integer multiples compose as
`k • (l • a) = (k * l) • a` in an abelian group. -/
theorem theorem_6_1_3_zsmul_zsmul {G : Type u} [AddCommGroup G] (k l : ℤ) (a : G) :
    k • (l • a) = (k * l) • a :=
  (mul_zsmul a k l).symm

/-- Theorem 6.1.3 (i), second equality: iterated integer multiples commute in both factor orders,
`k • (l • a) = l • (k • a)`, in an abelian group. -/
theorem theorem_6_1_3_zsmul_zsmul_eq_comm {G : Type u} [AddCommGroup G] (k l : ℤ) (a : G) :
    k • (l • a) = l • (k • a) :=
  zsmul_comm a l k

/-- Theorem 6.1.3 (ii): integer multiples of a fixed element add,
`(k + l) • a = k • a + l • a`, in an abelian group. -/
theorem theorem_6_1_3_add_zsmul {G : Type u} [AddCommGroup G] (k l : ℤ) (a : G) :
    (k + l) • a = k • a + l • a :=
  by rw [add_zsmul]

/-- Theorem 6.1.3 (iii): integer multiples distribute over sums,
`k • (a + b) = k • a + k • b`, in an abelian group. -/
theorem theorem_6_1_3_zsmul_add {G : Type u} [AddCommGroup G] (k : ℤ) (a b : G) :
    k • (a + b) = k • a + k • b :=
  zsmul_add a b k

/-
Theorem 6.1.3: canonical mathlib lemmas underlying the clauses above.
-/
#check @add_zsmul
#check @zsmul_add
#check @mul_zsmul
#check @mul_zsmul'
#check @zsmul_comm

end Ch6
