/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_3

/-!
# The quadratic quotient `ZMod p[X] / (X ^ 2 - d)`

Primitive layer for Shoup's Example 7.6.22. For a natural number `p` and `d : ZMod p`, the source's
polynomial `f := X ^ 2 - d` is `quadraticPolynomial p d`, the ring `E := ZMod p[X] / (f)` is
mathlib's `AdjoinRoot (quadraticPolynomial p d)`, and `ξ := [X]_f` is `ξ p d := AdjoinRoot.root f`.

The power basis `1, ξ` of the monic quadratic `f` gives the coordinate presentation `a + b * ξ`
through `ofPair` and `normalForm`, together with the cardinality `p ^ 2` (for `p ≠ 0`) and the
source's arithmetic rules `add_ofPair` and `mul_ofPair` and identity `ξ_sq`. The coordinate
uniqueness results are stated for `ZMod p` with `Nontrivial (ZMod p)` (equivalently `p ≠ 1`), since
only then does degree counting read off the coefficients of `C a + C b * X`.
-/

@[expose] public section

open Polynomial

namespace Ch7

namespace Example_7_6_22

/-- The source's polynomial `f := X ^ 2 - d ∈ ZMod p[X]`, the modulus of the quotient ring `E`. -/
noncomputable def quadraticPolynomial (p : ℕ) (d : ZMod p) : (ZMod p)[X] := X ^ 2 - C d

/-- The source's ring `E := ZMod p[X] / (f)` with `f := X ^ 2 - d`, i.e. mathlib's canonical
`AdjoinRoot (quadraticPolynomial p d) = ZMod p[X] ⧸ span {f}`. -/
noncomputable abbrev QuadraticQuotient (p : ℕ) (d : ZMod p) : Type :=
  AdjoinRoot (quadraticPolynomial p d)

/-- The source's class `ξ := [X]_f ∈ E`, mathlib's canonical root `AdjoinRoot.root f`. -/
noncomputable def ξ (p : ℕ) (d : ZMod p) : QuadraticQuotient p d :=
  AdjoinRoot.root (quadraticPolynomial p d)

/-- The polynomial `X ^ 2 - d` is monic, so the quotient admits the canonical power basis
`1, ξ`. -/
theorem quadraticPolynomial_monic (p : ℕ) (d : ZMod p) :
    (quadraticPolynomial p d).Monic :=
  monic_X_pow_sub_C d (by norm_num : (2 : ℕ) ≠ 0)

/-- The polynomial `X ^ 2 - d` has degree `2`; this is the dimension of the source's power basis
`1, ξ`. -/
theorem natDegree_quadraticPolynomial (p : ℕ) (d : ZMod p) :
    (quadraticPolynomial p d).natDegree = 2 := sorry

/-- The power basis `1, ξ` of the degree-`2` quotient `E` over `ZMod p`. -/
noncomputable def powerBasis (p : ℕ) (d : ZMod p) : PowerBasis (ZMod p) (QuadraticQuotient p d) :=
  AdjoinRoot.powerBasis' (quadraticPolynomial_monic p d)

/-- The linear dimension of `E` over `ZMod p` is `2`, read through the power basis `1, ξ`. -/
theorem finrank_quadraticQuotient (p : ℕ) (d : ZMod p) :
    Module.finrank (ZMod p) (QuadraticQuotient p d) = 2 := sorry

/-- The image of the polynomial `X ^ 2 - d` in `E` is `0`. -/
theorem mk_quadraticPolynomial (p : ℕ) (d : ZMod p) :
    AdjoinRoot.mk (quadraticPolynomial p d) (quadraticPolynomial p d) = 0 :=
  AdjoinRoot.mk_self

/-- The source's identity `ξ ^ 2 = d`, with `d` read in `E` through the canonical scalar map. -/
theorem ξ_sq (p : ℕ) (d : ZMod p) :
    ξ p d ^ 2 = algebraMap (ZMod p) (QuadraticQuotient p d) d := sorry

/-- The coefficient map `ZMod p[X] →+* E` sending `X` to `ξ` and constants to their classes. -/
noncomputable def ofPolynomial (p : ℕ) (d : ZMod p) : (ZMod p)[X] →+* QuadraticQuotient p d :=
  AdjoinRoot.mk (quadraticPolynomial p d)

/-- The source's class `a + b * ξ` determined by coordinates `a, b ∈ ZMod p`. -/
noncomputable def ofPair (p : ℕ) (d : ZMod p) (a b : ZMod p) : QuadraticQuotient p d :=
  ofPolynomial p d (C a + C b * X)

/-- The defining formula for `ofPair`: the class of `a + b * X` is `a * 1 + b * ξ`. -/
theorem ofPair_apply (p : ℕ) (d : ZMod p) (a b : ZMod p) :
    ofPair p d a b =
      algebraMap (ZMod p) (QuadraticQuotient p d) a
        + algebraMap (ZMod p) (QuadraticQuotient p d) b * ξ p d := sorry

/-- Two coordinate expressions giving the same class coincide: if `a + b ξ = a' + b' ξ` then
`a = a'` and `b = b'`. -/
theorem ofPair_eq_iff [Nontrivial (ZMod p)] (d : ZMod p) (a b a' b' : ZMod p) :
    ofPair p d a b = ofPair p d a' b' ↔ a = a' ∧ b = b' := sorry

/-- A coordinate expression `a + b ξ` is `0` only for `(a, b) = (0, 0)`. -/
theorem ofPair_eq_zero_iff [Nontrivial (ZMod p)] (d : ZMod p) (a b : ZMod p) :
    ofPair p d a b = 0 ↔ a = 0 ∧ b = 0 := sorry

/-- A nonzero class of `E` has a coordinate expression `a + b ξ` whose coordinates are not both
zero. -/
theorem exists_coordinates_ne_zero [Nontrivial (ZMod p)] (d : ZMod p)
    {z : QuadraticQuotient p d} (hz : z ≠ 0) :
    ∃ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) ∧ ofPair p d a b = z := sorry

/-- Every class in `E` is presented by its reduction modulo the monic polynomial `X ^ 2 - d`. -/
noncomputable def normalForm (p : ℕ) (d : ZMod p) (z : QuadraticQuotient p d) : ZMod p × ZMod p :=
  ((AdjoinRoot.modByMonicHom (quadraticPolynomial_monic p d) z).coeff 0,
    (AdjoinRoot.modByMonicHom (quadraticPolynomial_monic p d) z).coeff 1)

/-- The coordinates of `normalForm` are the constant and linear coefficients of the reduction
modulo `X ^ 2 - d`. -/
theorem normalForm_apply (p : ℕ) (d : ZMod p) (z : QuadraticQuotient p d) :
    normalForm p d z =
      ((AdjoinRoot.modByMonicHom (quadraticPolynomial_monic p d) z).coeff 0,
        (AdjoinRoot.modByMonicHom (quadraticPolynomial_monic p d) z).coeff 1) :=
  rfl

/-- The coordinates of the class `a + b * ξ` are `(a, b)`. -/
theorem normalForm_ofPair [Nontrivial (ZMod p)] (d : ZMod p) (a b : ZMod p) :
    normalForm p d (ofPair p d a b) = (a, b) := sorry

/-- Every class of `E` is `a + b * ξ` for its coordinates `normalForm`. -/
theorem ofPair_normalForm (p : ℕ) (d : ZMod p) (z : QuadraticQuotient p d) :
    ofPair p d (normalForm p d z).1 (normalForm p d z).2 = z := sorry

/-- Every class in `E` is uniquely of the form `a + b * ξ` with `a, b ∈ ZMod p`. -/
theorem existsUnique_ofPair [Nontrivial (ZMod p)] (d : ZMod p) (z : QuadraticQuotient p d) :
    ∃! ab : ZMod p × ZMod p, ofPair p d ab.1 ab.2 = z := sorry

/-- The source's addition rule:
`(a + b ξ) + (a' + b' ξ) = (a + a') + (b + b') ξ`. -/
theorem add_ofPair (p : ℕ) (d : ZMod p) (a b a' b' : ZMod p) :
    ofPair p d a b + ofPair p d a' b' = ofPair p d (a + a') (b + b') := sorry

/-- The source's multiplication rule, with the first factor's coordinates `a, b` and the second
factor's coordinates `a', b'`:
`(a + b ξ) * (a' + b' ξ) = (a a' + b b' d) + (a b' + a' b) ξ`. -/
theorem mul_ofPair (p : ℕ) (d : ZMod p) (a b a' b' : ZMod p) :
    ofPair p d a b * ofPair p d a' b' =
      ofPair p d (a * a' + b * b' * d) (a * b' + a' * b) := sorry

/-- The class `0 + 0 * ξ` is `0`. -/
theorem ofPair_zero_zero (p : ℕ) (d : ZMod p) : ofPair p d 0 0 = 0 := sorry

/-- A coordinate pair with `a = 0` and `b ≠ 0` is a nonzero class: `b * ξ ≠ 0`. -/
theorem ofPair_zero_ne_zero [Nontrivial (ZMod p)] (d : ZMod p) {b : ZMod p} (hb : b ≠ 0) :
    ofPair p d 0 b ≠ 0 := sorry

/-- The quotient `E = ZMod p[X] / (X ^ 2 - d)` is a finite type, with coordinates taken through
the power basis `1, ξ`. -/
noncomputable instance instFintype (p : ℕ) [Fintype (ZMod p)] (d : ZMod p) :
    Fintype (QuadraticQuotient p d) :=
  Fintype.ofEquiv (Fin (quadraticPolynomial p d).natDegree → ZMod p)
    ((Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p)
      (Fin (quadraticPolynomial p d).natDegree)).toEquiv.symm.trans
      ((powerBasis p d).basis.repr.toEquiv.symm))

/-- The source's cardinality `|E| = p ^ 2`. -/
theorem card_quadraticQuotient [NeZero p] (d : ZMod p) :
    Fintype.card (QuadraticQuotient p d) = p ^ 2 := sorry

/-- The reduction modulo `X ^ 2 - d` presents `E` as the coordinate set
`{a + b ξ | a b : ZMod p}`, each element arising from a unique pair of coordinates. -/
theorem existsUnique_ofPair_source {p m : ℕ} (hp : p = 2 * m + 1) (d : (ZMod p)ˣ)
    (z : QuadraticQuotient p (d : ZMod p)) :
    ∃! ab : ZMod p × ZMod p, ofPair p (d : ZMod p) ab.1 ab.2 = z := sorry

/-- The identity `ξ ^ 2 = d` in `E` for an odd prime `p = 2 * m + 1` and `d ∈ (ZMod p)ˣ`. -/
theorem xi_sq {p m : ℕ} (hp : p = 2 * m + 1) (d : (ZMod p)ˣ) :
    ξ p (d : ZMod p) ^ 2 =
      algebraMap (ZMod p) (QuadraticQuotient p (d : ZMod p)) (d : ZMod p) := sorry

/-- The addition rule `(a + b ξ) + (a' + b' ξ) = (a + a') + (b + b') ξ`. -/
theorem add_ofPair_source {p m : ℕ} (hp : p = 2 * m + 1) (d : (ZMod p)ˣ)
    (a b a' b' : ZMod p) :
    ofPair p (d : ZMod p) a b + ofPair p (d : ZMod p) a' b' =
      ofPair p (d : ZMod p) (a + a') (b + b') := sorry

/-- The multiplication rule
`(a + b ξ) · (a' + b' ξ) = (a a' + b b' d) + (a b' + a' b) ξ`. -/
theorem mul_ofPair_source {p m : ℕ} (hp : p = 2 * m + 1) (d : (ZMod p)ˣ)
    (a b a' b' : ZMod p) :
    ofPair p (d : ZMod p) a b * ofPair p (d : ZMod p) a' b' =
      ofPair p (d : ZMod p) (a * a' + b * b' * (d : ZMod p)) (a * b' + a' * b) := sorry

/-- In the square case `d = c ^ 2` with `c ∈ (ZMod p)ˣ`, there is a ring isomorphism
`E ≃+* ZMod p × ZMod p` mapping `a + b ξ` to `(a + b c, a - b c)`. -/
theorem exists_splitEquiv {p m : ℕ} (hp : p = 2 * m + 1) (d c : (ZMod p)ˣ)
    (hd : (d : ZMod p) = (c : ZMod p) ^ 2) :
    ∃ e : QuadraticQuotient p (d : ZMod p) ≃+* (ZMod p × ZMod p),
      ∀ a b : ZMod p,
        e (ofPair p (d : ZMod p) a b) = (a + b * (c : ZMod p), a - b * (c : ZMod p)) := sorry

/-- In the square case `d = c ^ 2` with `c ∈ (ZMod p)ˣ`, the quotient `E` is not a field. -/
theorem not_isField_of_isSquare {p m : ℕ} (hp : p = 2 * m + 1) (d c : (ZMod p)ˣ)
    (hd : (d : ZMod p) = (c : ZMod p) ^ 2) :
    ¬ IsField (QuadraticQuotient p (d : ZMod p)) := sorry

/-- In the nonsquare case, all `a b : ZMod p` not both zero satisfy `a ^ 2 - b ^ 2 d ≠ 0`. -/
theorem norm_ne_zero_of_not_isSquare {p m : ℕ} (hp : p = 2 * m + 1)
    (hpp : p.Prime) (d : (ZMod p)ˣ) (hd : ¬ IsSquare d) (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 - b ^ 2 * (d : ZMod p) ≠ 0 := sorry

/-- The modulus `X ^ 2 - C d` is irreducible over `ZMod p` when `p` is prime and `d` is not a
square, via the prime case of `X ^ p - C a`. -/
theorem irreducible_quadraticPolynomial [Fact p.Prime] (d : (ZMod p)ˣ) (hd : ¬ IsSquare d) :
    Irreducible (quadraticPolynomial p (d : ZMod p)) := sorry

/-- In the nonsquare case, `E := ZMod p[X] / (X ^ 2 - d)` is a field (via irreducibility of
`X ^ 2 - d`), the proof-only form of the canonical field structure on `AdjoinRoot`. -/
theorem isField_of_not_isSquare [Fact p.Prime] (d : (ZMod p)ˣ) (hd : ¬ IsSquare d) :
    IsField (QuadraticQuotient p (d : ZMod p)) := sorry

/-- Every nonzero class of `E` in the nonsquare case has a two-sided inverse, the field property
read off from `irreducible_quadraticPolynomial` and mathlib's field structure on `AdjoinRoot`. -/
theorem exists_mul_eq_one_of_ne_zero [Fact p.Prime] (d : (ZMod p)ˣ) (hd : ¬ IsSquare d)
    (z : QuadraticQuotient p (d : ZMod p)) (hz : z ≠ 0) :
    ∃ w : QuadraticQuotient p (d : ZMod p), z * w = 1 ∧ w * z = 1 := sorry

/-- In the nonsquare case, the class `a - b ξ` divided by the norm `a ^ 2 - b ^ 2 d` has
coordinates `(a / (a ^ 2 - b ^ 2 d), -(b / (a ^ 2 - b ^ 2 d)))` and is the inverse of `a + b ξ`
for `(a, b) ≠ (0, 0)`: the explicit inverse formula of the source. -/
theorem mul_invCandidates_of_not_isSquare [Fact p.Prime] (d : (ZMod p)ˣ) (hd : ¬ IsSquare d)
    (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    ofPair p (d : ZMod p) a b *
        ofPair p (d : ZMod p) (a / (a ^ 2 - b ^ 2 * (d : ZMod p)))
          (-(b / (a ^ 2 - b ^ 2 * (d : ZMod p)))) = 1 := sorry

/-- In the nonsquare case, the source's inverse formula
`(a + b ξ)⁻¹ = (a - b ξ) / (a ^ 2 - b ^ 2 d)` with coordinates
`(a / (a ^ 2 - b ^ 2 d), -(b / (a ^ 2 - b ^ 2 d)))` for `(a, b) ≠ (0, 0)`, where the inverse is
taken in the field structure `(isField_of_not_isSquare d hd).toField`. -/
theorem inv_eq_ofPair_of_not_isSquare [Fact p.Prime] (d : (ZMod p)ˣ) (hd : ¬ IsSquare d)
    (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    (isField_of_not_isSquare d hd).toField.toInv.inv (ofPair p (d : ZMod p) a b) =
      ofPair p (d : ZMod p) (a / (a ^ 2 - b ^ 2 * (d : ZMod p)))
        (-(b / (a ^ 2 - b ^ 2 * (d : ZMod p)))) := sorry

/-- The norm of `a + b ξ` is the product with its conjugate `a - b ξ`, namely
`a ^ 2 - b ^ 2 d` (for `p ≠ 1`). -/
theorem ofPair_mul_conj [Nontrivial (ZMod p)] (d : ZMod p) (a b : ZMod p) :
    ofPair p d a b * ofPair p d a (-b) = ofPair p d (a ^ 2 - b ^ 2 * d) 0 := sorry

/-- For an odd prime `p`, some `d ∈ (ZMod p)ˣ` is not a square, so the nonsquare case
`E = ZMod p[ξ]` is realised. -/
theorem exists_nonsquare {p : ℕ} (hpp : p.Prime) (hpodd : Odd p) :
    ∃ d : (ZMod p)ˣ, ¬ IsSquare d := sorry

end Example_7_6_22

end Ch7

end
