/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Group.Prod

/-!
# Unit groups and the Chinese remainder theorem

The unit-level Chinese remainder isomorphism, used to reduce the structure of `ℤₙ*` to prime
power moduli.
-/

namespace Ch7

public section

/-- The unit-level Chinese remainder isomorphism: reduction of a unit of `ZMod (m * n)` to the
pair of its reductions modulo `m` and modulo `n`, for coprime `m` and `n`. -/
noncomputable def unitCRT {m n : ℕ} (hmn : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hmn).toMulEquiv).trans MulEquiv.prodUnits

/-- First coordinate of `unitCRT hmn a`: `a` reduced modulo `m`. -/
theorem unitCRT_fst {m n : ℕ} (hmn : m.Coprime n) (a : (ZMod (m * n))ˣ) :
    ((unitCRT hmn a).1 : ZMod m) = ZMod.unitsMap (dvd_mul_right m n) a :=
  sorry

/-- Second coordinate of `unitCRT hmn a`: `a` reduced modulo `n`. -/
theorem unitCRT_snd {m n : ℕ} (hmn : m.Coprime n) (a : (ZMod (m * n))ˣ) :
    ((unitCRT hmn a).2 : ZMod n) = ZMod.unitsMap (dvd_mul_left n m) a :=
  sorry

end

end Ch7
