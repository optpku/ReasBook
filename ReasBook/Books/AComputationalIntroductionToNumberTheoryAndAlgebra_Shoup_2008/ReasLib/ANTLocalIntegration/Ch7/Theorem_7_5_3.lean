/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Defs

public section

/-!
# Theorem 7.5.3: multiplication respects congruence modulo an ideal

Shoup, §7.3 Ideals and quotient rings (Theorem 7.19):

> Suppose `I` is an ideal of a ring `R`. For all `a, a', b, b' ∈ R`, if
> `a ≡ a' (mod I)` and `b ≡ b' (mod I)`, then `a * b ≡ a' * b' (mod I)`.

Following Notation 7.5.3, congruence modulo `I` is membership of the difference in `I`.
-/

universe u

namespace Ch7

/-- Theorem 7.5.3: congruence modulo an ideal `I` is compatible with multiplication, in the
project's difference-membership form: if `a - a' ∈ I` and `b - b' ∈ I`, then
`a * b - a' * b' ∈ I`. -/
theorem mul_congr {R : Type u} [CommRing R] (I : Ideal R) (a a' b b' : R)
    (ha : a - a' ∈ I) (hb : b - b' ∈ I) : a * b - a' * b' ∈ I :=
  Ideal.mul_sub_mul_mem I ha hb

/-- Bridge companion for Theorem 7.5.3: multiplication respects equality of cosets
modulo an ideal. If `[a]_I = [a']_I` and `[b]_I = [b']_I`, then
`[a * b]_I = [a' * b']_I` in `R ⧸ I`. -/
theorem mk_mul_eq_mk_mul {R : Type u} [CommRing R] (I : Ideal R) (a a' b b' : R)
    (ha : Ideal.Quotient.mk I a = Ideal.Quotient.mk I a')
    (hb : Ideal.Quotient.mk I b = Ideal.Quotient.mk I b') :
    Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I (a' * b') :=
  by simp only [map_mul, ha, hb]

end Ch7

end
