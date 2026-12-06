/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Notation 6.1.7: the integer multiple `k · a` of an element of an abelian group

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 147.




This source notation is exactly mathlib's canonical integer scalar multiplication `k • a` on an
additive abelian group, so no new mathematical owner is introduced here: the displayed clauses are
mathlib lemmas. The block comment below binds each source clause to its canonical owner and then
checks those owners. The distributivity laws `(k + ℓ) · a = k · a + ℓ · a` and
`k · (a + b) = k · a + k · b` belong to Theorem 6.4 and are not asserted here.
-/

public section

universe u

variable {G : Type u} [AddCommGroup G]

/-
Notation 6.1.7

The integer multiple `k · a` (also written `ka`) of an element `a` of an additive abelian group `G`
is the repeated sum `∑_{i = 1}^{k} a`, extended to all integers `k`. It is mathlib's canonical
integer scalar multiplication `k • a`, following mathlib's `zsmul` function of the `SMul ℤ` action.

The displayed laws are:
  * `1a = a`               ↔ `one_zsmul`;
  * `(−1)a = −a`           ↔ `neg_one_zsmul`;
  * `k · (−a) = −(k · a)`  ↔ `zsmul_neg'` (the source's "inverse").
-/
variable (a : G) (k : ℤ)

#check (k • a : G)

#check (@one_zsmul G _ a)

#check (@neg_one_zsmul G _ a)

#check (@zsmul_neg' G _ a k)

end

public section
namespace Ch6
theorem notation_6_1_7_zsmul_of_repeated_sum {G : Type u} [AddCommGroup G]
    (a : G) (k : ℕ) :
    (k : ℤ) • a = (List.replicate k a).sum ∧
      (-(k : ℤ)) • a = -(List.replicate k a).sum := by sorry
end Ch6
end
