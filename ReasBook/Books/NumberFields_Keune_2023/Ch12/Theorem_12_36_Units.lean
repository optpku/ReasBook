/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

@[expose] public section

noncomputable section

universe u

namespace GaloisModule

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

noncomputable def unitsRep : Rep.{u} ℤ (Gal(L/K)) :=
  Rep.of (Representation.ofMulDistribMulAction (Gal(L/K)) Lˣ)

theorem unitsRep_ρ_apply (a : Gal(L/K)) (u : Lˣ) :
    (unitsRep K L).ρ a (Additive.ofMul u) = Additive.ofMul (a • u) := rfl

/-- The relative norm `N_K^L : Lˣ →* Kˣ` on units, `Units.map (Algebra.norm K)`. -/
noncomputable def norm_units : Lˣ →* Kˣ :=
  Units.map (Algebra.norm K : L →* K)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The defining formula of `norm_units`: on underlying elements it is `Algebra.norm K`. -/
theorem norm_units_apply (u : Lˣ) : ((norm_units K L u : Kˣ) : K) = Algebra.norm K (u : L) :=
  rfl

/-- The image `N_K^L(Lˣ)` of the relative norm, as a subgroup of `Kˣ`. -/
def norm_subgroup : Subgroup Kˣ :=
  (norm_units K L).range

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Membership in `norm_subgroup K L`: `u` is a relative norm of a unit of `L`. -/
theorem mem_norm_subgroup {u : Kˣ} : u ∈ norm_subgroup K L ↔ ∃ v : Lˣ, norm_units K L v = u :=
  MonoidHom.mem_range

end GaloisModule
