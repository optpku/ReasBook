/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Splitting a cyclic factor of order `2 ^ e` off a finite abelian product

Shoup, Exercise 6.6.4(a) (Exercise 6.49) presents a finite abelian group with a unique element of
order `2` as `Z_{2^e} × Z_{m_1} × ⋯ × Z_{m_k}` with `e > 0` and all `m_i` odd. This module owns the
concrete factor carrier `splitProduct`, an explicit sum type with a distinguished `Fin 1` summand
for the `2`-power factor and `t` further summands, together with its canonical API: the factor
projections, `Nontrivial`/`Fintype` instances, the cardinality formula, and the fact that the
group element of order `2` is supported on the `2`-power factor with value `2 ^ (e - 1)`.

The carrier is indexed by the exponent `e` of the power of two and by the remaining factor family
`m : Fin (t + 1) → ℕ`, whose index `0` entry is unused by the carrier and whose entries
`Fin.succ i`, `i : Fin t`, are the source's `m_i`.
-/

public section

universe u

namespace Ch6

/-- `splitProduct t e m` is the additive factor `Z_{2^e} × (Z_{m (Fin.succ 0)} × ⋯)`: a sum type
with the distinguished `2`-power summand `Fin 1 × ZMod (2 ^ e)`, so that the exponent `e` stays
observable in the type, and the `t` remaining summands `ZMod (m (Fin.succ i))`. -/
abbrev splitProduct (t e : ℕ) (m : Fin (t + 1) → ℕ) : Type :=
  Fin 1 × (ZMod (2 ^ e) × ((i : Fin t) → ZMod (m (Fin.succ i))))

/-- The distinguished `2`-power component of an element of `splitProduct t e m`. -/
def splitPowerComponent {t e : ℕ} {m : Fin (t + 1) → ℕ} (x : splitProduct t e m) : ZMod (2 ^ e) :=
  x.2.1

/-- The remaining components of an element of `splitProduct t e m`. -/
def splitOddComponent {t e : ℕ} {m : Fin (t + 1) → ℕ} (x : splitProduct t e m) :
    (i : Fin t) → ZMod (m (Fin.succ i)) :=
  x.2.2

/-- The element of `splitProduct t e m` with prescribed `2`-power component `a` and remaining
components `b`. -/
def splitProductMk {t e : ℕ} (m : Fin (t + 1) → ℕ) (a : ZMod (2 ^ e))
    (b : (i : Fin t) → ZMod (m (Fin.succ i))) : splitProduct t e m :=
  (0, a, b)

/-- An element of `splitProduct t e m` is determined by its `2`-power component together with its
remaining components. -/
theorem splitProduct_ext {t e : ℕ} {m : Fin (t + 1) → ℕ} {x : splitProduct t e m}
    {a : ZMod (2 ^ e)} {b : (i : Fin t) → ZMod (m (Fin.succ i))}
    (ha : splitPowerComponent x = a) (hb : splitOddComponent x = b) :
    x = splitProductMk m a b := by
  obtain ⟨i, a', b'⟩ := x
  obtain rfl : i = 0 := Subsingleton.elim i 0
  change (0, a', b') = (0, a, b)
  rw [← ha, ← hb]
  rfl

/-- `splitProductMk` reads off the prescribed `2`-power component. -/
theorem splitPowerComponent_splitProductMk {t e : ℕ} (m : Fin (t + 1) → ℕ) (a : ZMod (2 ^ e))
    (b : (i : Fin t) → ZMod (m (Fin.succ i))) : splitPowerComponent (splitProductMk m a b) = a := by
  sorry

/-- `splitProductMk` reads off the prescribed remaining components. -/
theorem splitOddComponent_splitProductMk {t e : ℕ} (m : Fin (t + 1) → ℕ) (a : ZMod (2 ^ e))
    (b : (i : Fin t) → ZMod (m (Fin.succ i))) : splitOddComponent (splitProductMk m a b) = b := by
  sorry

/-- `splitProduct t e m` is finite. -/
instance splitProduct_fintype (t e : ℕ) (m : Fin (t + 1) → ℕ) [∀ i, NeZero (m (Fin.succ i))] :
    Fintype (splitProduct t e m) :=
  inferInstance

/-- The cardinality of `splitProduct t e m` is `2 ^ e` times the product of the remaining
factors. -/
theorem splitProduct_card {t e : ℕ} {m : Fin (t + 1) → ℕ} [∀ i, NeZero (m (Fin.succ i))] :
    Fintype.card (splitProduct t e m) = 2 ^ e * ∏ i : Fin t, m (Fin.succ i) := by
  sorry

/-- `splitProduct t e m` is nontrivial as soon as its `2`-power summand is nontrivial. -/
instance splitProduct_nontrivial (t e : ℕ) (m : Fin (t + 1) → ℕ) [Nontrivial (ZMod (2 ^ e))] :
    Nontrivial (splitProduct t e m) :=
  inferInstance

/-- `2 ^ (e - 1)` is the element of order `2` of the cyclic group `ZMod (2 ^ e)` when `0 < e`. -/
theorem addOrderOf_pow_two_pred_zmod {e : ℕ} (he : 0 < e) :
    addOrderOf ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 2 := by
  sorry

/-- In `splitProduct t e m` with `0 < e`, the element supported on the `2`-power factor with value
`2 ^ (e - 1)` is the unique element of order `2`; all remaining factors are odd-order and hence
have no element of order `2`. -/
theorem splitProduct_unique_addOrderOf_two {t e : ℕ} (m : Fin (t + 1) → ℕ) (he : 0 < e)
    (hodd : ∀ i : Fin t, Odd (m (Fin.succ i))) {x : splitProduct t e m}
    (hx : addOrderOf x = 2) : x = splitProductMk m ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) 0 := by
  sorry

end Ch6

end
