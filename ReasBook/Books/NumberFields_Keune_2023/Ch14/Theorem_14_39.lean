/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Equality
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_AllModuli
public import NumberFields_Keune_2023.Ch14.Exercise_14_40_LocalNorm
public import Mathlib.FieldTheory.Galois.Basic

/-! # Theorem 14.10 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

universe u

open scoped Pointwise NumberField
open IsDedekindDomain NFHasse
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
/-- The Hasse norm theorem: in a cyclic extension an element of Kˣ is a
global norm exactly when it is a local norm at all finite and infinite places. -/
theorem mem_normUnitsSubgroup_iff_isLocalNormEverywhere_of_cyclic
    (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] (a : Kˣ) :
    a ∈ normUnitsSubgroup K L ↔ IsLocalNormEverywhere K L a := by
  refine ⟨everywhere,fun ha => ?_⟩
  obtain ⟨r,hr⟩ := ramified_support K L
  obtain ⟨s,hrs,has,hs,hb⟩ := choose_support (L := L) a r
  obtain ⟨t,ht⟩ := upstairs L s
  have hu (p) (hp : p ∉ s) : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal :=
    Classical.byContradiction fun h => hp (hrs (hr p h))
  choose Q hQ using FractionalIdeal.NFSup.above (K := K) L
  obtain ⟨m,hm,_,hc⟩ := product_level Q
    (fun p => ⟨congrArg HeightOneSpectrum.asIdeal (hQ p).symm⟩) s
  let T := (divisor t).ker.map (Units.map (Algebra.norm K : L →* K))
  let R := m.normUnitsOneModSubgroup L
  have hpos : 0 < R.index := by
    change 0 < Nat.card (m.artinUnitQuotient L)
    rw [hc]
    exact Nat.mul_pos (Finset.prod_pos fun _ _ => Nat.card_pos) (pow_pos (by decide) _)
  have he : T.relIndex (divisor s).ker * Module.finrank K L = R.index :=
    (unit_index ht hs hu Q hQ).trans hc.symm
  have hle : T ≤ normUnitsSubgroup K L := Subgroup.map_le_range _ _
  have hk := force_kernel R (divisor s).ker T _ (le_inf (hle.trans le_sup_left)
    (norm_maps ht hu)) hpos (hb m hm) he
  exact hle (hk ⟨all_moduli ha m,has⟩)

end NumberField
