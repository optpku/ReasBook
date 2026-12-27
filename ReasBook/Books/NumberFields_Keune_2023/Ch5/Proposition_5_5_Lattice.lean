/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

universe u

def IsZLatticeInSubspace {E : Type u} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E) : Prop :=
  ∃ (m : ℕ) (v : Fin m → E), LinearIndependent ℝ v ∧ L = Submodule.span ℤ (Set.range v)

theorem isZLatticeInSubspace_iff_exists_basis {E : Type u} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) :
    IsZLatticeInSubspace L ↔
      ∃ (m : ℕ) (b : Module.Basis (Fin m) ℝ (Submodule.span ℝ (L : Set E))),
        L = Submodule.span ℤ (Set.range fun i ↦ (b i : E)) := by
  constructor
  · rintro ⟨m, v, hi, rfl⟩
    let W := Submodule.span ℝ (Set.range v)
    have he := Submodule.span_span_of_tower ℤ ℝ (Set.range v)
    let b := (Module.Basis.span hi).map (LinearEquiv.ofEq W _ he.symm)
    refine ⟨m, b, ?_⟩
    have hb (i : Fin m) : (b i : E) = v i := by
      change ((LinearEquiv.ofEq W _ he.symm) (Module.Basis.span hi i) : E) = v i
      exact Module.Basis.coe_span_apply hi i
    simp only [hb]
  · rintro ⟨m, b, hb⟩
    let W := Submodule.span ℝ (L : Set E)
    exact ⟨m, W.subtype ∘ b, b.linearIndependent.map' W.subtype
      (LinearMap.ker_eq_bot.mpr W.injective_subtype), hb⟩

/-- A lattice in an `ℝ`-linear subspace is finitely generated as a `ℤ`-submodule, since it is the
`ℤ`-span of a finite family. -/
theorem IsZLatticeInSubspace.fg {E : Type u} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E}
    (h : IsZLatticeInSubspace L) : L.FG := by
  obtain ⟨m, v, _, rfl⟩ := h
  exact Submodule.fg_span (Set.finite_range v)

/-- Mathlib's `IsZLattice ℝ L` (a discrete `ℤ`-submodule spanning `E` over `ℝ`) exhibits `L` as a
lattice in the subspace `⊤` in the sense of `IsZLatticeInSubspace`, by taking a `ℤ`-basis of `L`
and applying `Module.Basis.ofZLatticeBasis`. -/
theorem IsZLattice.isZLatticeInSubspace {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] (h : IsZLattice ℝ L) :
    IsZLatticeInSubspace L := by
  let b := Module.finBasis ℤ L
  exact ⟨_, b.ofZLatticeBasis ℝ, (b.ofZLatticeBasis ℝ).linearIndependent,
    (b.ofZLatticeBasis_span ℝ).symm⟩
