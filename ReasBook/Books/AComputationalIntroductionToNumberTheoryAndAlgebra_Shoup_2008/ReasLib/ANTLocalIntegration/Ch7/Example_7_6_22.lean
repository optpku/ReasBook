/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.AdjoinRoot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_6_22_Quadratic

/-!
# Example 7.6.22 (Shoup, Example 7.60): the quadratic quotient `ZMod p[ξ]`

For an odd prime `p = 2 * m + 1` and `d ∈ (ZMod p)ˣ`, the source sets `f := X ^ 2 - d ∈ ZMod p[X]`
and `E := ZMod p[X] / (f) = ZMod p[ξ]` with `ξ := [X]_f`. This file is the source-facing entry;
the reusable arithmetic API lives in `Ch7.Example_7_6_22_Quadratic`, where `f` is
`quadraticPolynomial p d`, `E` is mathlib's `AdjoinRoot (quadraticPolynomial p d)`, `ξ` is `ξ p d`,
and `a + b ξ` is `ofPair p d a b`.

The hypotheses `p = 2 * m + 1` (oddness) and `p.Prime` of the source are kept explicit in the
clauses that need them; `Nontrivial (ZMod p)` and `Fintype (ZMod p)` are supplied by
`ZMod p` itself for odd primes.
-/

@[expose] public section

namespace Ch7

namespace Example_7_6_22

open Polynomial

/-- Example 7.6.22 (1): for an odd prime `p = 2 * m + 1` and `d ∈ (ZMod p)ˣ`, every element of
`E := ZMod p[X] / (X ^ 2 - d) = ZMod p[ξ]` is uniquely `a + b ξ` with `a, b ∈ ZMod p`. -/
theorem sourceRepresentation {p m : ℕ} (hp : p = 2 * m + 1) (d : (ZMod p)ˣ)
    (z : QuadraticQuotient p (d : ZMod p)) :
    ∃! ab : ZMod p × ZMod p, ofPair p (d : ZMod p) ab.1 ab.2 = z :=
  sorry

/-- Example 7.6.22 (2): for an odd prime `p = 2 * m + 1` and `d ∈ (ZMod p)ˣ`, the cardinality of
`E := ZMod p[X] / (X ^ 2 - d)` is `p ^ 2`. -/
theorem card_source {p m : ℕ} (hp : p = 2 * m + 1) (hpp : p.Prime) (d : (ZMod p)ˣ) :
    haveI : NeZero p := ⟨hpp.ne_zero⟩
    letI : Fintype (ZMod p) := ZMod.fintype p
    letI : Fintype (QuadraticQuotient p (d : ZMod p)) := instFintype p (d : ZMod p)
    Fintype.card (QuadraticQuotient p (d : ZMod p)) = p ^ 2 := by
  classical
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  rw [card_quadraticQuotient]

/-- Example 7.6.22 (3): for an odd prime `p = 2 * m + 1` and `d ∈ (ZMod p)ˣ`, we have
`ξ ^ 2 = d` in `E`, where `d` is read in `E` by the canonical scalar map. -/
theorem xi_sq_source {p m : ℕ} (hp : p = 2 * m + 1) (d : (ZMod p)ˣ) :
    ξ p (d : ZMod p) ^ 2 =
      algebraMap (ZMod p) (QuadraticQuotient p (d : ZMod p)) (d : ZMod p) :=
  sorry

/-- Example 7.6.22 (4): for an odd prime `p = 2 * m + 1`, `d ∈ (ZMod p)ˣ` and
`a b a' b' ∈ ZMod p`, the addition rule is
`(a + b ξ) + (a' + b' ξ) = (a + a') + (b + b') ξ`. -/
theorem add_source {p m : ℕ} (hp : p = 2 * m + 1) (d : (ZMod p)ˣ)
    (a b a' b' : ZMod p) :
    ofPair p (d : ZMod p) a b + ofPair p (d : ZMod p) a' b' =
      ofPair p (d : ZMod p) (a + a') (b + b') :=
  sorry

/-- Example 7.6.22 (5): for an odd prime `p = 2 * m + 1`, `d ∈ (ZMod p)ˣ` and
`a b a' b' ∈ ZMod p`, the multiplication rule is
`(a + b ξ) · (a' + b' ξ) = (a a' + b b' d) + (a b' + a' b) ξ`. -/
theorem mul_source {p m : ℕ} (hp : p = 2 * m + 1) (d : (ZMod p)ˣ)
    (a b a' b' : ZMod p) :
    ofPair p (d : ZMod p) a b * ofPair p (d : ZMod p) a' b' =
      ofPair p (d : ZMod p) (a * a' + b * b' * (d : ZMod p)) (a * b' + a' * b) :=
  sorry

/-- Example 7.6.22 (6): in the square case `d = c ^ 2` with `c ∈ (ZMod p)ˣ` for an odd prime
`p = 2 * m + 1`, the modulus factors as `f = (X - c) (X + c)`, i.e.
`X ^ 2 - d = (X - C c) * (X + C c)`. -/
theorem quadraticPolynomial_factor {p m : ℕ} (hp : p = 2 * m + 1) (d c : (ZMod p)ˣ)
    (hd : (d : ZMod p) = (c : ZMod p) ^ 2) :
    quadraticPolynomial p (d : ZMod p) =
      (X - C (c : ZMod p)) * (X + C (c : ZMod p)) :=
  sorry

/-- Example 7.6.22 (7): in the square case `d = c ^ 2` with `c ∈ (ZMod p)ˣ` for an odd prime
`p = 2 * m + 1`, the map `a + b ξ ↦ (a + b c, a - b c)` is a ring isomorphism
`E ≃+* ZMod p × ZMod p`. -/
noncomputable def splitEquiv {p m : ℕ} (hp : p = 2 * m + 1) (d c : (ZMod p)ˣ)
    (hd : (d : ZMod p) = (c : ZMod p) ^ 2) :
    QuadraticQuotient p (d : ZMod p) ≃+* (ZMod p × ZMod p) :=
  (exists_splitEquiv hp d c hd).choose

/-- Example 7.6.22 (7): the square-case isomorphism `splitEquiv` sends the class `a + b ξ` to
`(a + b c, a - b c)`. -/
theorem splitEquiv_source {p m : ℕ} (hp : p = 2 * m + 1) (d c : (ZMod p)ˣ)
    (hd : (d : ZMod p) = (c : ZMod p) ^ 2) (a b : ZMod p) :
    splitEquiv hp d c hd (ofPair p (d : ZMod p) a b) =
      (a + b * (c : ZMod p), a - b * (c : ZMod p)) :=
  (exists_splitEquiv hp d c hd).choose_spec a b

/-- Example 7.6.22 (7) (1): the square-case ring isomorphism `E ≃+* ZMod p × ZMod p` exists. -/
theorem squareCaseIsomorphism {p m : ℕ} (hp : p = 2 * m + 1) (d c : (ZMod p)ˣ)
    (hd : (d : ZMod p) = (c : ZMod p) ^ 2) :
    ∃ e : QuadraticQuotient p (d : ZMod p) ≃+* (ZMod p × ZMod p),
      ∀ a b : ZMod p,
        e (ofPair p (d : ZMod p) a b) = (a + b * (c : ZMod p), a - b * (c : ZMod p)) :=
  ⟨splitEquiv hp d c hd, splitEquiv_source hp d c hd⟩

/-- Example 7.6.22 (7) (2): the inverse isomorphism `ZMod p × ZMod p ≃+* E` of the square case,
so that transport in both directions of the coordinate computation is available. -/
noncomputable def splitEquivSymm {p m : ℕ} (hp : p = 2 * m + 1) (d c : (ZMod p)ˣ)
    (hd : (d : ZMod p) = (c : ZMod p) ^ 2) :
    (ZMod p × ZMod p) ≃+* QuadraticQuotient p (d : ZMod p) :=
  (splitEquiv hp d c hd).symm

/-- Example 7.6.22 (8): in the square case `d = c ^ 2` with `c ∈ (ZMod p)ˣ` for an odd prime
`p = 2 * m + 1`, the ring `E` is not a field. -/
theorem squareCaseNotField {p m : ℕ} (hp : p = 2 * m + 1) (d c : (ZMod p)ˣ)
    (hd : (d : ZMod p) = (c : ZMod p) ^ 2) :
    ¬ IsField (QuadraticQuotient p (d : ZMod p)) :=
  sorry

/-- Example 7.6.22 (9): in the nonsquare case `d ∉ ((ZMod p)ˣ) ^ 2` for an odd prime
`p = 2 * m + 1`, every `a b ∈ ZMod p` not both zero satisfies `a ^ 2 - b ^ 2 d ≠ 0`. -/
theorem norm_ne_zero_source {p m : ℕ} (hp : p = 2 * m + 1) (hpp : p.Prime)
    (d : (ZMod p)ˣ) (hd : ¬ IsSquare d) (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 - b ^ 2 * (d : ZMod p) ≠ 0 :=
  sorry

/-- Example 7.6.22 (10): in the nonsquare case `d ∉ ((ZMod p)ˣ) ^ 2` for an odd prime `p`,
`E := ZMod p[X] / (X ^ 2 - d)` is a field, realized as mathlib's `AdjoinRoot` of the irreducible
modulus `X ^ 2 - d`; this is `isField_of_not_isSquare` at the source surface. -/
theorem nonsquareCaseIsField {p : ℕ} (hpp : p.Prime)
    (d : (ZMod p)ˣ) (hd : ¬ IsSquare d) :
    IsField (QuadraticQuotient p (d : ZMod p)) :=
  @isField_of_not_isSquare p ⟨hpp⟩ d hd

/-- Example 7.6.22 (11): in the nonsquare case `d ∉ ((ZMod p)ˣ) ^ 2` for a prime `p`, the
explicit inverse formula of the source holds: for `(a, b) ≠ (0, 0)`, the conjugate `a - b ξ`
divided by the nonzero norm `a ^ 2 - b ^ 2 d`, i.e. the class with coordinates
`(a / (a ^ 2 - b ^ 2 d), -(b / (a ^ 2 - b ^ 2 d)))`, is a right inverse of `a + b ξ`. -/
theorem inverseFormula_source {p : ℕ} (hpp : p.Prime) (d : (ZMod p)ˣ) (hd : ¬ IsSquare d)
    (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    haveI : Fact p.Prime := ⟨hpp⟩
    ofPair p (d : ZMod p) a b *
        ofPair p (d : ZMod p) (a / (a ^ 2 - b ^ 2 * (d : ZMod p)))
          (-(b / (a ^ 2 - b ^ 2 * (d : ZMod p)))) = 1 :=
  sorry

/-- Example 7.6.22 (11) (1): the inverse candidate is also a left inverse, i.e.
`(a - b ξ)/(a ^ 2 - b ^ 2 d)` times `a + b ξ` is `1`. -/
theorem inverseFormula_comm {p : ℕ} (hpp : p.Prime) (d : (ZMod p)ˣ) (hd : ¬ IsSquare d)
    (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    haveI : Fact p.Prime := ⟨hpp⟩
    ofPair p (d : ZMod p) (a / (a ^ 2 - b ^ 2 * (d : ZMod p)))
        (-(b / (a ^ 2 - b ^ 2 * (d : ZMod p)))) * ofPair p (d : ZMod p) a b = 1 :=
  sorry

/-- Example 7.6.22 (11) (2): the source's fraction form
`(a + b ξ)⁻¹ = (a - b ξ) / (a ^ 2 - b ^ 2 d)` for `(a, b) ≠ (0, 0)` in the nonsquare case,
with the inverse taken in the canonical field structure obtained from irreducibility of
`X ^ 2 - d`. -/
theorem inverseFormula_inv {p : ℕ} (hpp : p.Prime) (d : (ZMod p)ˣ) (hd : ¬ IsSquare d)
    (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    haveI : Fact p.Prime := ⟨hpp⟩
    (isField_of_not_isSquare d hd).toField.toInv.inv (ofPair p (d : ZMod p) a b) =
      ofPair p (d : ZMod p) (a / (a ^ 2 - b ^ 2 * (d : ZMod p)))
        (-(b / (a ^ 2 - b ^ 2 * (d : ZMod p)))) :=
  sorry

/-- Example 7.6.22 (12): for an odd prime `p`, some `d ∈ (ZMod p)ˣ` is not a square, so the
nonsquare case above is realized. -/
theorem exists_nonsquare_source {p : ℕ} (hpp : p.Prime) (hpodd : Odd p) :
    ∃ d : (ZMod p)ˣ, ¬ IsSquare d :=
  exists_nonsquare hpp hpodd


end Example_7_6_22

end Ch7

end
