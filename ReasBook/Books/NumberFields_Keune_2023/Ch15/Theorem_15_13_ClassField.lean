/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Example_19_69_Conorm
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Finite.Defs

@[expose] public section

noncomputable section

universe u

namespace NumberField

def HasClassField (K : Type u) [Field K] [NumberField K] (HK : Type u) [CommGroup HK]
    (X : Subgroup HK) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
    (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L)
    (HL : Type u) (_ : Group HL) (ι : Type u) (_ : Preorder ι) (_ : IsDirectedOrder ι),
    ∃ S : ConormSystem K L HK HL ι, S.HLK = X

variable {K : Type u} [Field K] [NumberField K]

theorem hasClassField_iff {HK : Type u} [CommGroup HK] (X : Subgroup HK) :
    HasClassField K HK X ↔
      ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L)
        (HL : Type u) (_ : Group HL) (ι : Type u) (_ : Preorder ι) (_ : IsDirectedOrder ι),
        ∃ S : ConormSystem K L HK HL ι, S.HLK = X := Iff.rfl

/-- Introduction rule for `HasClassField`: for a commutative character group `H(K)`, a finite
abelian extension `L : K` together with a conorm system `S` whose kernel
`H(L : K) = S.HLK = ker ν_L^K` equals `X` is a class field for `X`. -/
theorem HasClassField.of_kernel_eq {HK : Type u} [CommGroup HK] {X : Subgroup HK} {L : Type u}
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {HL : Type u} [Group HL] {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
    (S : ConormSystem K L HK HL ι) (h : S.HLK = X) : HasClassField K HK X  :=
  ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,HL,inferInstance,
    ι,inferInstance,inferInstance,S,h⟩

end NumberField
