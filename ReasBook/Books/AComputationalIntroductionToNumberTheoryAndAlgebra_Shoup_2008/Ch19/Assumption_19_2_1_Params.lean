/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The standing finite-field parameters of §19.2 (`Assumption 19.2.1`)

For the remainder of §19.2 a finite field `F` has cardinality `q = p ^ w`, where `p` is its
characteristic, `p` is prime, and `w ≥ 1`. This module owns the reusable parameter carrier
`FiniteFieldParams F`, parametrized by `F`, together with the canonical construction
`finiteFieldParams F` whose data are `ringChar F`, the exponent from `FiniteField.card`, and
`Fintype.card F`.
-/

public section

universe u

namespace Ch19

/-- The parameter data attached to a finite field `F` in `Assumption 19.2.1`: a prime `p` that
is the characteristic of `F`, a natural number `w ≥ 1`, and a natural number `q` equal to both
`p ^ w` and the cardinality of `F`. -/
structure FiniteFieldParams (F : Type u) [Field F] [Fintype F] where
  /-- The characteristic `p` of `F`. -/
  p : ℕ
  /-- The exponent `w` with `q = p ^ w`. -/
  w : ℕ
  /-- The cardinality `q` of `F`. -/
  q : ℕ
  /-- The source's condition that `p` is prime. -/
  hp : p.Prime
  /-- The source's condition `w ≥ 1`. -/
  hw : 1 ≤ w
  /-- The source's condition `q = p ^ w`. -/
  hq : q = p ^ w
  /-- `p` is the characteristic of `F`. -/
  hchar : p = ringChar F

namespace FiniteFieldParams

variable {F : Type u} [Field F] [Fintype F]

/-- The cardinality condition `q = Fintype.card F` follows from `q = p ^ w` and
`FiniteField.card`. -/
theorem card_eq (P : FiniteFieldParams F) : P.q = Fintype.card F := sorry

/-- The characteristic condition `CharP F P.p` for the parameters of `F`. -/
theorem charP (P : FiniteFieldParams F) : CharP F P.p := sorry

/-- The prime-power form `p ^ w = Fintype.card F` of the parameters of `F`. -/
theorem pow_eq_card (P : FiniteFieldParams F) : P.p ^ P.w = Fintype.card F := sorry

/-- The cardinality component `P.q` is a prime power, matching
`FiniteField.isPrimePow_card`. -/
theorem isPrimePow_q (P : FiniteFieldParams F) : IsPrimePow P.q := sorry

/-- The exponent `P.w` is positive. -/
theorem w_pos (P : FiniteFieldParams F) : 0 < P.w := sorry

end FiniteFieldParams

/-- The canonical parameters of a finite field `F`: its characteristic `p = ringChar F`, the
exponent `w` supplied by `FiniteField.card`, and the cardinality `q = Fintype.card F`. -/
noncomputable def finiteFieldParams (F : Type u) [Field F] [Fintype F] : FiniteFieldParams F :=
  match Classical.choose (FiniteField.card F (ringChar F)),
      Classical.choose_spec (FiniteField.card F (ringChar F)) with
  | w, ⟨hp, hq⟩ =>
    { p := ringChar F
      w := (w : ℕ)
      q := Fintype.card F
      hp := hp
      hw := w.pos
      hq := hq
      hchar := rfl }

/-- The characteristic of `F` is the parameter `p` of `finiteFieldParams F`. -/
theorem finiteFieldParams_charAt (F : Type u) [Field F] [Fintype F] :
    CharP F (finiteFieldParams F).p :=
  (finiteFieldParams F).charP

/-- The cardinality equation for the canonical parameters of `F`. -/
theorem finiteFieldParams_card (F : Type u) [Field F] [Fintype F] :
    (finiteFieldParams F).q = Fintype.card F :=
  (finiteFieldParams F).card_eq

/-- The primality of the characteristic parameter of `finiteFieldParams F`. -/
theorem finiteFieldParams_prime (F : Type u) [Field F] [Fintype F] :
    (finiteFieldParams F).p.Prime :=
  (finiteFieldParams F).hp

/-- The positivity of the exponent parameter of `finiteFieldParams F`. -/
theorem finiteFieldParams_w_pos (F : Type u) [Field F] [Fintype F] :
    1 ≤ (finiteFieldParams F).w :=
  (finiteFieldParams F).hw

/-- The prime-power equation for the canonical parameters of `F`. -/
theorem finiteFieldParams_pow (F : Type u) [Field F] [Fintype F] :
    (finiteFieldParams F).q = (finiteFieldParams F).p ^ (finiteFieldParams F).w :=
  (finiteFieldParams F).hq

/-- The parameters of a finite field are independent of the chosen witness. -/
theorem finiteFieldParams_unique (F : Type u) [Field F] [Fintype F]
    (P Q : FiniteFieldParams F) : P = Q := sorry

end Ch19
