/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import NumberFields_Keune_2023.Ch18.Notation_18_19
public import NumberFields_Keune_2023.Ch18.Corollary_18_72_NormCoefficient
public import NumberFields_Keune_2023.Ch18.Proposition_18_133_Exceptional
public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

noncomputable section

universe u v

namespace NumberField

open Representation

/-- On a vector fixed by a subgroup, its unnormalized norm acts by the subgroup order. -/
theorem smul_normElement_eq_card_smul_of_mem_invariant {G : Type u} [Group G] [Fintype G]
    {A : Type v} [AddCommGroup A] (ρ : Representation ℤ G A) {U : Subgroup G}
    {y : A} (hy : y ∈ invariants (ρ.comp U.subtype)) :
    (Representation.asAlgebraHom ρ) (normElement U) y = Nat.card U • y := by
  classical
  have hfix : ∀ g : U, ρ (g : G) y = y := hy
  simp only [normElement_def, map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single_one]
  change (∑ g : U, ρ (g : G) y) = _
  simp [hfix, Nat.card_eq_fintype_card]

/-- The action of a norm relation `π_G(x)` on a vector: if `∑_U c_U U` is the support expansion
of `x ∈ ℤΣ(G)`, then `π_G(x)` acts on `a : A` as the combination `∑_U c_U • (N_U • a)`. -/
theorem toFinsupp_smul_eq_sum_normElement_smul {G : Type u} [Group G] [Fintype G]
    {A : Type v} [AddCommGroup A] (ρ : Representation ℤ G A)
    (x : FreeAbelianGroup (Subgroup G)) (a : A) :
    (Representation.asAlgebraHom ρ) (normMap G x) a =
      ∑ U ∈ (FreeAbelianGroup.toFinsupp x).support,
        (FreeAbelianGroup.toFinsupp x) U •
          (Representation.asAlgebraHom ρ) (normElement U) a := by
  classical
  let n := FreeAbelianGroup.toFinsupp x
  have h : x = ∑ U ∈ n.support, n U • FreeAbelianGroup.of U := by
    calc
      x = Finsupp.toFreeAbelianGroup n := (Finsupp.toFreeAbelianGroup_toFinsupp x).symm
      _ = Finsupp.toFreeAbelianGroup (∑ U ∈ n.support, Finsupp.single U (n U)) :=
        congrArg Finsupp.toFreeAbelianGroup (Finsupp.sum_single n).symm
      _ = _ := by simp only [map_sum, Finsupp.toFreeAbelianGroup_single]
  rw [show normMap G x = ∑ U ∈ n.support, n U • normElement U by
    conv_lhs => rw [h]
    simp only [map_sum, map_zsmul, normMap_of]]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, n]

/-- Coefficient-form bridge: if `∑_U n_U U` is a norm relation of a finite group `G`, then
`n_{1} • a ∈ A₀` for every `a : A`. -/
theorem smul_invariantSum_of_isNormRelation {G : Type u} [Group G] [Fintype G]
    {A : Type v} [AddCommGroup A] (ρ : Representation ℤ G A) {n : Subgroup G →₀ ℤ}
    (hn : IsNormRelation n) :
    ∀ a : A, n ⊥ • a ∈ invariantSum ρ := by
  classical
  intro x
  by_cases hcoeff : n ⊥ = 0
  · simp [hcoeff]
  have hbot : (⊥ : Subgroup G) ∈ n.support := Finsupp.mem_support_iff.mpr hcoeff
  let orbitSum (U : Subgroup G) := ∑ g : U, ρ (g : G) x
  have hnorm : ∑ U ∈ n.support, n U • orbitSum U = 0 := by
    have h := congrArg (fun a : MonoidAlgebra ℤ G ↦ Representation.asAlgebraHom ρ a x)
      ((isNormRelation_iff n).mp hn)
    simpa only [orbitSum, normElement_def, map_sum, map_zsmul, LinearMap.sum_apply,
      LinearMap.smul_apply, Representation.asAlgebraHom_single_one, map_zero,
      LinearMap.zero_apply] using h
  have hfix (U : Subgroup G) (hu : U ≠ ⊥) : orbitSum U ∈ invariantSum ρ := by
    apply (le_iSup (fun V : {V : Subgroup G // V ≠ ⊥} ↦
      Representation.invariants (ρ.comp V.1.subtype)) ⟨U, hu⟩ :
      Representation.invariants (ρ.comp U.subtype) ≤ invariantSum ρ)
    rw [Representation.mem_invariants]
    intro u
    change ρ (u : G) (∑ g : U, ρ (g : G) x) = ∑ g : U, ρ (g : G) x
    rw [map_sum]
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft u) (fun g : U ↦ ρ (g : G) x)
  have hmem : (∑ U ∈ n.support.erase ⊥, n U • orbitSum U) ∈ invariantSum ρ := by
    exact Submodule.sum_mem _ fun U hU ↦
      Submodule.smul_mem _ _ (hfix U (Finset.mem_erase.mp hU).1)
  have horbit : orbitSum ⊥ = x := by
    simp only [orbitSum, Fintype.sum_unique]
    have hd : ((default : (⊥ : Subgroup G)) : G) = 1 :=
      Subgroup.mem_bot.mp (default : (⊥ : Subgroup G)).property
    rw [hd]
    exact DFunLike.congr_fun (map_one ρ) x
  rw [← Finset.sum_erase_add _ _ hbot, horbit] at hnorm
  rw [eq_neg_of_add_eq_zero_right hnorm]
  exact Submodule.neg_mem _ hmem

/-- Finiteness-only bridge to the bundled kernel `NR(G)`: for a finite group `G` and a `G`-module
`A`, if `∑_U n_U U` is a norm relation, then `n_{1} • a ∈ A₀` for every `a : A`. -/
theorem smul_invariantSum_of_mem_normRelation {G : Type u} [Group G] [Fintype G]
    {A : Type v} [AddCommGroup A] (ρ : Representation ℤ G A) {n : Subgroup G →₀ ℤ}
    (hn : Finsupp.toFreeAbelianGroup n ∈ normRelation G) :
    ∀ a : A, n ⊥ • a ∈ invariantSum ρ :=
  smul_invariantSum_of_isNormRelation ρ ((isNormRelation_iff_mem_normRelation n).mpr hn)

end NumberField
