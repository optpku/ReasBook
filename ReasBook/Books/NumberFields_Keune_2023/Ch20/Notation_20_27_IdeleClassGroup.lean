/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_19_Idele
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

/-- The idèle class group `C(K) = J(K)/Kˣ` of a number field `K`: the quotient of the idèle group
`J(K) = (AdeleRing (𝓞 K) K)ˣ` by the subgroup of principal idèles, i.e. by the image of the
diagonal embedding `Kˣ →* J(K)`. -/
abbrev IdeleClassGroup : Type u :=
  IdeleGroup K ⧸ principalIdeleSubgroup K

/-- The canonical projection `J(K) →* C(K)` from the idèle group `J(K)` onto the idèle class group
`C(K) = J(K)/Kˣ`. -/
def IdeleClassGroup.mk : IdeleGroup K →* IdeleClassGroup K :=
  QuotientGroup.mk' (principalIdeleSubgroup K)

/-- The canonical projection `J(K) →* C(K)` is surjective. -/
theorem IdeleClassGroup.mk_surjective : Function.Surjective (IdeleClassGroup.mk K) :=
  QuotientGroup.mk'_surjective _

/-- The class of a principal idèle is trivial in `C(K) = J(K)/Kˣ`, i.e. the projection `J(K) →* C(K)`
kills the subgroup `Kˣ` of principal idèles. -/
lemma IdeleClassGroup.mk_principalIdele (x : Kˣ) :
    IdeleClassGroup.mk K (principalIdele K x) = 1 :=
  (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩

end NumberField
