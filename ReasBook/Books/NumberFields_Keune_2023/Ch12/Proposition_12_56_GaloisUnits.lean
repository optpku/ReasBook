/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_52
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

noncomputable section

open scoped NumberField

universe u v

namespace NumberField

section GaloisExtension

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [IsGalois K L]

namespace Units

instance instMulDistribMulActionGalUnits : MulDistribMulAction Gal(L/K) (𝓞 L)ˣ :=
  _root_.Units.mulDistribMulActionRight

end Units

namespace InfinitePlace

noncomputable def decompositionConj (p : InfinitePlace K)
    (h : IsRamified K (placeAbove K L p)) : Gal(L/K) :=
  Classical.choose
    (exists_isConj_of_isRamified (k := K) (K := L) (φ := (placeAbove K L p).embedding)
      ((mk_embedding (placeAbove K L p)).symm ▸ h))

end InfinitePlace

end GaloisExtension

section NumberFieldExtension

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [NumberField L]

namespace Units

open NumberField.InfinitePlace

open scoped Classical in
noncomputable def galoisBaseUnit (p : InfinitePlace K) : (𝓞 L)ˣ :=
  if h : IsRamified K (placeAbove K L p) then
    unitAbove K L p * (decompositionConj K L p h • unitAbove K L p)
  else unitAbove K L p

noncomputable def galoisPlaceUnit (q : InfinitePlace L) : (𝓞 L)ˣ :=
  Classical.choose
      (exists_smul_eq_of_comap_eq
        ((Classical.choose_spec
          (comap_surjective (k := K) (K := L) (q.comap (algebraMap K L)))).trans rfl)) •
    galoisBaseUnit K L (q.comap (algebraMap K L))

end Units

end NumberFieldExtension

end NumberField
