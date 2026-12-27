/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map

@[expose] public section

noncomputable section

universe u

namespace LocalField

def nthPowerUnits (F : Type u) [Field F] (n : ℕ) : Subgroup Fˣ :=
  (Subgroup.map (powMonoidHom n) ⊤)

/-- Membership in `F^{*n}`: a unit `a` of `F` lies in `F^{*n}` if and only if `a = v ^ n` for some
unit `v` of `F`. -/
theorem mem_nthPowerUnits_iff {F : Type u} [Field F] {n : ℕ} {a : Fˣ} :
    a ∈ nthPowerUnits F n ↔ ∃ v : Fˣ, v ^ n = a := by
  constructor
  · rintro ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, Subgroup.mem_top _, hv⟩

/-- The `n`-th power of a unit lies in the `n`-th power subgroup `F^{*n}`. -/
theorem pow_mem_nthPowerUnits {F : Type u} [Field F] (v : Fˣ) (n : ℕ) :
    v ^ n ∈ nthPowerUnits F n := by
  exact ⟨v, Subgroup.mem_top _, rfl⟩

end LocalField
