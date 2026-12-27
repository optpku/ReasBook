/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Constructions

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

/-- The idèle group `J(K) = A(K)ˣ` of a number field `K`: the group of units of the adèle ring of
`K`, equipped with the topology induced by the embedding `x ↦ (x, x⁻¹)` into
`A(K) × A(K)`. -/
abbrev IdeleGroup (K : Type u) [Field K] [NumberField K] := (AdeleRing (𝓞 K) K)ˣ

/-- The embedding `Kˣ →* J(K)` of the units of `K` into the idèle group `J(K)`, given by the
units of the diagonal embedding `K → A(K)`; its image is the subgroup of principal idèles. -/
def principalIdele (K : Type u) [Field K] [NumberField K] : Kˣ →* IdeleGroup K :=
  Units.map (algebraMap K (AdeleRing (𝓞 K) K))

/-- A principal idèle `principalIdele K x` is the diagonal adèle `(x)ᵥ` of `x`, i.e. its
underlying adèle is `algebraMap K (AdeleRing (𝓞 K) K) x`. -/
@[simp]
lemma principalIdele_apply (K : Type u) [Field K] [NumberField K] (x : Kˣ) :
    ((principalIdele K x : IdeleGroup K) : AdeleRing (𝓞 K) K) =
      algebraMap K (AdeleRing (𝓞 K) K) x := rfl

/-- The subgroup `Kˣ ≤ J(K)` of the idèle group `J(K)` consisting of the principal idèles, i.e.
the image of the embedding `principalIdele K : Kˣ →* J(K)`. -/
def principalIdeleSubgroup (K : Type u) [Field K] [NumberField K] : Subgroup (IdeleGroup K) :=
  (principalIdele K).range

/-- Membership in the subgroup of principal idèles of `J(K)`: an idèle is principal exactly when
it is the diagonal idèle `principalIdele K y` of some unit `y : Kˣ`. -/
lemma mem_principalIdeleSubgroup (K : Type u) [Field K] [NumberField K] {x : IdeleGroup K} :
    x ∈ principalIdeleSubgroup K ↔ ∃ y : Kˣ, principalIdele K y = x := Iff.rfl

/-- The embedding `Kˣ →* J(K)` of the units of `K` into the idèle group is injective, so `Kˣ` is
identified with the subgroup of principal idèles of `J(K)`. -/
lemma principalIdele_injective (K : Type u) [Field K] [NumberField K] :
    Function.Injective (principalIdele K) := by
  intro x y h
  apply Units.ext
  exact AdeleRing.algebraMap_injective (𝓞 K) K
    (congrArg (fun u : IdeleGroup K ↦ (u : AdeleRing (𝓞 K) K)) h)

end NumberField
