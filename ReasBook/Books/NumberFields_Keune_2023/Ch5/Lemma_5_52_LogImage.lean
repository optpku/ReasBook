/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Remark_5_88_Mesh
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

universe u

open NumberField NumberField.InfinitePlace
open scoped NumberField

namespace NumberField.Units

noncomputable section

variable (K : Type u) [Field K] [NumberField K]

noncomputable def psiUnitLattice : Submodule ℤ (InfinitePlace K → ℝ) :=
  Submodule.span ℤ (Set.range (psiUnit K))

/-- The defining formula of `NumberField.Units.psiUnitLattice`: `Γ = ψ(𝓞 Kˣ)` is the `ℤ`-span of
the `ψ`-values of the units of `𝓞 K` inside `ℝ^{r+s} = InfinitePlace K → ℝ`. -/
theorem psiUnitLattice_def :
    psiUnitLattice K = Submodule.span ℤ (Set.range (psiUnit K)) := rfl

theorem psiUnitLattice_eq_map :
    psiUnitLattice K = Submodule.map (psiUnitHom K).toIntLinearMap ⊤ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact ⟨Additive.ofMul u, Submodule.mem_top, rfl⟩
  · rintro _ ⟨u, _, rfl⟩
    exact Submodule.subset_span ⟨u.toMul, rfl⟩

/-- The membership characterization of `NumberField.Units.psiUnitLattice`: a point of `ℝ^{r+s}`
lies in `Γ = ψ(𝓞 Kˣ)` exactly when it is `psiUnit K ε` for some unit `ε` of `𝓞 K`. -/
theorem mem_psiUnitLattice (x : InfinitePlace K → ℝ) :
    x ∈ psiUnitLattice K ↔ ∃ ε : (𝓞 K)ˣ, psiUnit K ε = x := by
  rw [psiUnitLattice_eq_map]
  exact ⟨fun ⟨u, _, h⟩ ↦ ⟨u.toMul, h⟩, fun ⟨u, h⟩ ↦ ⟨Additive.ofMul u, Submodule.mem_top, h⟩⟩

/-- The introduction rule for `NumberField.Units.psiUnitLattice`: `ψ` of a unit of `𝓞 K` lies in
`Γ = ψ(𝓞 Kˣ)`. -/
theorem psiUnit_mem_psiUnitLattice (ε : (𝓞 K)ˣ) : psiUnit K ε ∈ psiUnitLattice K := (mem_psiUnitLattice K _).2 ⟨ε, rfl⟩

theorem coe_psiUnitLattice :
    (psiUnitLattice K : Set (InfinitePlace K → ℝ)) = Set.range (psiUnit K) := Set.ext (fun x ↦ mem_psiUnitLattice K x)

end

end NumberField.Units
