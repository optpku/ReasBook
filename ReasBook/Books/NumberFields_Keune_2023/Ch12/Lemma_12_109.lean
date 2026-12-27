/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Lemma_12_109_CyclicNormalForm
public import NumberFields_Keune_2023.Ch12.Proposition_12_110_NormImage
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RepresentationTheory.Basic

/-! # Lemma 12.47 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u v w

namespace MonoidAlgebra.CyclicNormalForm

theorem linearMap_mulLeft_cyclicNonidentity_range_eq_top
    {R : Type u} [CommRing R] {G : Type v} [Group G] [Fintype G]
    {V : Type w} [AddCommGroup V] [Module R V] [Module R[G] V] [IsScalarTower R R[G] V]
    {σ : G} (hgen : ∀ x : G, x ∈ Subgroup.zpowers σ)
    (hinv : IsUnit (Nat.card G : R))
    (hnorm : ∀ v : V, MonoidAlgebra.normElementMap R (Subgroup.zpowers σ) • v = 0) :
    LinearMap.range (DistribSMul.toLinearMap R V (cyclicNonidentity R σ) : V →ₗ[R] V) = ⊤ :=
  linearMap_mulLeft_cyclicNonidentity_surjective σ hgen hinv hnorm

end MonoidAlgebra.CyclicNormalForm

namespace Representation

theorem normImage_zpowers_eq_top_of_norm_eq_zero
    {R : Type u} [CommRing R] {G : Type v} [Group G] [Fintype G]
    {V : Type w} [AddCommGroup V] [Module R V] [Module R[G] V] [IsScalarTower R R[G] V]
    (ρ : Representation R G V) {σ : G} (hgen : ∀ x : G, x ∈ Subgroup.zpowers σ)
    (hinv : IsUnit (Nat.card G : R))
    (hρ : ∀ g : G, ∀ x : V,
      ρ g x = (DistribSMul.toLinearMap R V (MonoidAlgebra.of R G g) : V →ₗ[R] V) x)
    (hnorm : ρ.asAlgebraHom
        (MonoidAlgebra.normElementMap R (Subgroup.zpowers σ) : R[G]) = 0) :
    LinearMap.range (LinearMap.id - ρ σ) = ⊤ := by
  classical
  have hkill (a : V) : MonoidAlgebra.normElementMap R (Subgroup.zpowers σ) • a = 0 := by
    unfold MonoidAlgebra.normElementMap at hnorm ⊢
    have hh := congrArg (fun f : Module.End R V => f a) hnorm
    simpa only [map_sum, Representation.asAlgebraHom_single_one, Finset.sum_smul,
      LinearMap.sum_apply, LinearMap.zero_apply, hρ, MonoidAlgebra.of_apply,
      DistribSMul.toLinearMap_apply] using hh
  have hop : LinearMap.id - ρ σ = DistribSMul.toLinearMap R V
      (MonoidAlgebra.CyclicNormalForm.cyclicNonidentity R σ) := by
    ext a
    rw [LinearMap.sub_apply, LinearMap.id_apply, hρ]
    change a - (MonoidAlgebra.of R G σ) • a = _
    simp [MonoidAlgebra.CyclicNormalForm.cyclicNonidentity, sub_smul, MonoidAlgebra.of_apply]
  rw [hop]
  exact MonoidAlgebra.CyclicNormalForm.linearMap_mulLeft_cyclicNonidentity_surjective σ hgen hinv hkill

end Representation
