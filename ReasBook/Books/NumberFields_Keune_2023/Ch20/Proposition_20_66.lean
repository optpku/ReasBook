/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_66_GaloisAction
public import NumberFields_Keune_2023.Ch20.Proposition_20_66_SAdeleDescent

/-! # Proposition 20.31 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

namespace AdeleRing

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem fixedPoints_eq (E : GaloisAdeleExtension K L) :
    E.fixedAdeleSubring = E.adelRingHom.range := le_antisymm E.fixedAdeleSubring_le_range E.range_le_fixedAdeleSubring

theorem mem_fixedPoints_iff (E : GaloisAdeleExtension K L) {a : AdeleRing (𝓞 L) L} :
    a ∈ E.fixedAdeleSubring ↔ a ∈ E.adelRingHom.range := by
  rw [fixedPoints_eq]

/-- The fixed-point formula for the canonical transport on a Galois extension. -/
theorem canonical_fixedPoints_eq (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    let E := GaloisAdeleExtension.canonical K L
    E.fixedAdeleSubring = (AdeleDescent.embed K L).range :=
  fixedPoints_eq (GaloisAdeleExtension.canonical K L)

end AdeleRing

namespace IdeleGroup

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem fixedPoints_eq (E : GaloisAdeleExtension K L) :
    E.fixedIdeleSubgroup = E.toMonoidHom.range := by
  ext x
  exact E.toMonoidHom_range_eq_fixed x

theorem mem_fixedPoints_iff (E : GaloisAdeleExtension K L) {x : IdeleGroup L} :
    x ∈ E.fixedIdeleSubgroup ↔ x ∈ E.toMonoidHom.range := by
  rw [fixedPoints_eq]

/-- The fixed-point formula for the canonical transport on a Galois extension. -/
theorem canonical_fixedPoints_eq (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    let E := GaloisAdeleExtension.canonical K L
    E.fixedIdeleSubgroup = (Units.map (AdeleDescent.embed K L).toMonoidHom).range :=
  fixedPoints_eq (GaloisAdeleExtension.canonical K L)

end IdeleGroup

end NumberField
