/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# The four-element field `E = ZMod 2[X]/(X ^ 2 + X + 1)` and its additive structure

Reusable additive API for Shoup's Example 7.40 (carried under this item's label `Example 7.5.7`).
The polynomial `f := X ^ 2 + X + 1` generates an irreducible quadratic over `ZMod 2`, and the
quotient `E := (ZMod 2)[X]/(f)` is mathlib's `AdjoinRoot f := Polynomial (ZMod 2) ⧸ span {f}` with
its canonical commutative-ring structure. Following the decision ladder, no new ring owner is
introduced: the residue class `[·]_f` is `AdjoinRoot.mk f`, the class of `X` is
`AdjoinRoot.root f`, and the source's four named elements `00, 01, 10, 11` are `0`, `1`,
`root f`, `root f + 1`.

The source observes that "addition of two elements in `E` corresponds to just computing the
bit-wise exclusive-or of their names" and that "as an additive group, `E` is isomorphic to the
additive group `Z₂ × Z₂`". This module makes that additive structure reusable: `toProd` is the
additive equivalence `E ≃+ (ZMod 2 × ZMod 2)` recording each class by `(coeff 0, coeff 1)` of
its canonical degree-`< 2` representative, and `add_xor` reads `+` on `E` as pointwise
`ZMod 2`-addition (XOR) of those bit pairs. The isomorphisms of `E` with `Z₂ × Z₂` are the
building blocks of the later items (the multiplication table, and cyclicity of `E *`), so they
live here in a directly importable module rather than in the full example file.
-/

open Polynomial

public section

namespace Ch7

namespace Example_7_5_7

/-- The source's polynomial `f := X ^ 2 + X + 1 ∈ ZMod 2[X]`, the modulus defining
`E := AdjoinRoot f`. -/
noncomputable def f : (ZMod 2)[X] := X ^ 2 + X + 1

/-- The source's field `E := (ZMod 2)[X]/(f)` with `f := X ^ 2 + X + 1`. This is mathlib's
`AdjoinRoot f`, i.e. `Polynomial (ZMod 2) ⧸ span {f}`; the abbreviation only supplies a short
canonical name and is not a new owner. -/
abbrev E : Type := AdjoinRoot f

/-- The polynomial `f := X ^ 2 + X + 1` over `ZMod 2` is monic, so `E` has the finite
`ZMod 2`-basis `1, X` and exactly `4 = 2 ^ 2` elements. -/
theorem f_monic : Monic f := by
  have h : f = X ^ 2 + (X + 1) := by
    unfold f
    ring
  rw [h]
  exact monic_X_pow_add (by compute_degree!)

/-- The source's element `00 := [0]_f`, the residue class of `0`. -/
noncomputable def e00 : E := 0

/-- The source's element `01 := [1]_f`, the residue class of `1`. -/
noncomputable def e01 : E := 1

/-- The source's element `10 := [X]_f`, the residue class of `X`; this is `AdjoinRoot.root f`. -/
noncomputable def e10 : E := AdjoinRoot.root f

/-- The source's element `11 := [X + 1]_f`, the residue class of `X + 1`. -/
noncomputable def e11 : E := AdjoinRoot.root f + 1

/-- The `ZMod 2`-power basis `1, X` of `E`, used to equip `E` with a canonical `Fintype`. -/
noncomputable def powerBasis : PowerBasis (ZMod 2) E :=
  AdjoinRoot.powerBasis' f_monic

/-- `E` is finite, with the `Fintype` structure transported along the `ZMod 2`-basis `1, X`. -/
noncomputable instance instFintype : Fintype E :=
  Module.fintypeOfFintype powerBasis.basis

/-- The quadratic `f := X ^ 2 + X + 1` over `ZMod 2` is irreducible (it has no root in `ZMod 2`
and is not constant), so `E := AdjoinRoot f` is a field; this is the source's "`E` is in fact a
field" condition, recorded as the canonical `Fact` instance that `AdjoinRoot.instField` consumes. -/
instance f_irreducible : Fact (Irreducible f) :=
  ⟨sorry⟩

/-- `E` is in fact a field: `AdjoinRoot.instField` applied to the irreducibility of
`f := X ^ 2 + X + 1`. This named instance lives in the directly importable companion module so that
later items (such as the finite-field example `Example 7.5.9`) can infer the field structure on `E`
without importing the full `Example 7.5.7` source file. -/
noncomputable instance instField : Field E :=
  AdjoinRoot.instField

/-- The `(coeff 0, coeff 1)` reading of an element of `E` through its canonical degree-`< 2`
representative `AdjoinRoot.modByMonicHom f`. This is the concrete bit-pair function underlying the
additive equivalence `toProd`. -/
noncomputable def bitsFun (x : E) : ZMod 2 × ZMod 2 :=
  let r := AdjoinRoot.modByMonicHom f_monic x
  (r.coeff 0, r.coeff 1)

/-- The additive isomorphism of `E`: as an additive group, `E` is isomorphic to
`ZMod 2 × ZMod 2 = Z₂ × Z₂`. This is the source's "as an additive group, `E` is isomorphic to
the additive group `Z₂ × Z₂`", realized concretely by reading a class through the `(coeff 0,
coeff 1)` pair of its canonical degree-`< 2` representative. -/
noncomputable def toProd : E ≃+ (ZMod 2 × ZMod 2) where
  toFun := bitsFun
  invFun y := AdjoinRoot.mk _ (C y.1 + C y.2 * X)
  left_inv := sorry
  right_inv := sorry
  map_add' := sorry

/-- The decoding `bitsFun` agrees with the `toFun` of the additive equivalence `toProd`, so later
proofs can pass between the `(coeff 0, coeff 1)` reading and the additive-group structure. -/
theorem bitsFun_eq_toProd (x : E) : bitsFun x = toProd x := by
  change bitsFun x = toProd.toFun x
  rfl

/-- The additive equivalence `toProd` applied to a sum is the pointwise sum of the bit pairs, the
source's "bit-wise exclusive-or" of the names `00`, `01`, `10`, `11`. -/
theorem add_xor (a b : E) : toProd (a + b) = toProd a + toProd b :=
  map_add toProd a b

/-- The additive equivalence `toProd` is a bijection on the four named elements: `E` has exactly
`card E = card (ZMod 2 × ZMod 2) = 4` elements. -/
theorem card_E : Fintype.card E = 4 := by
  rw [Fintype.card_congr toProd.toEquiv]
  simp

/-- As an additive group, `E` is a Klein four-group: `toProd` transports the canonical
`ZMod 2 × ZMod 2` structure, so `E` has four elements and exponent two. This named instance lets
later items infer the additive shape of `E` without importing the full example file. -/
noncomputable instance isAddKleinFour : IsAddKleinFour E where
  card_four := by rw [Nat.card_eq_fintype_card]; exact card_E
  exponent_two := sorry

end Example_7_5_7

end Ch7

end
