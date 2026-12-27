/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Modular
public import NumberFields_Keune_2023.Ch4.Theorem_4_51_RepresentativeDomain

/-! # Theorem 4.28 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Complex hiding I
open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

namespace ModularGroup

theorem existsUnique_mem_fdReps_of_orbit (z : ℍ) :
    ∃! w : ℍ, w ∈ fdReps ∧ w ∈ MulAction.orbit (SL(2, ℤ)) z := by
  obtain ⟨w, hw, hwz⟩ := exists_mem_fdReps_orbit z
  refine ⟨w, ⟨hw, hwz⟩, ?_⟩
  rintro v ⟨hv, hvz⟩
  have hvw : v ∈ MulAction.orbit (SL(2, ℤ)) w := by
    obtain ⟨g, hg⟩ := hwz
    obtain ⟨k, hk⟩ := hvz
    refine ⟨k * g⁻¹, ?_⟩
    change g • z = w at hg
    change k • z = v at hk
    change (k * g⁻¹) • w = v
    rw [← hg, mul_smul, inv_smul_smul, hk]
  exact eq_of_mem_fdReps_of_mem_orbit hw hv hvw

end ModularGroup
