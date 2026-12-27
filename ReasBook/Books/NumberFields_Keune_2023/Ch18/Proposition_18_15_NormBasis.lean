/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_72_NormCoefficient
public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.SetLike.Fintype

@[expose] public section

open scoped ArithmeticFunction.Moebius

noncomputable section

universe u

namespace NumberField

open Classical in

def noncyclicSubgroups (G : Type u) [Group G] [Fintype G] : Finset (Subgroup G) :=
  Finset.univ.filter (fun U : Subgroup G ↦ ¬ IsCyclic U)

abbrev CyclicSubgroup (G : Type u) [Group G] [Fintype G] : Type u :=
  {H : Subgroup G // H ∈ cyclicSubgroups G}

abbrev NoncyclicSubgroup (G : Type u) [Group G] [Fintype G] : Type u :=
  {U : Subgroup G // U ∈ noncyclicSubgroups G}

open Classical in

def cyclicSubgroupSum (G : Type u) [Group G] [Fintype G] :
    FreeAbelianGroup (Subgroup G) →+ FreeAbelianGroup (CyclicSubgroup G) :=
  FreeAbelianGroup.lift fun U ↦
    ∑ H ∈ (cyclicSubgroups G).attach.filter (fun H ↦ H.1 ≤ U), FreeAbelianGroup.of H

open Classical in

def moebiusSubgroupSum (G : Type u) [Group G] [Fintype G] :
    FreeAbelianGroup (CyclicSubgroup G) →+ FreeAbelianGroup (Subgroup G) :=
  FreeAbelianGroup.lift fun H ↦
    ∑ H' ∈ (cyclicSubgroups G).filter (fun H' ↦ H' ≤ H.1),
      (μ (H'.relIndex H.1)) • FreeAbelianGroup.of H'

open Classical in

def normBasisElement {G : Type u} [Group G] [Fintype G] (U : Subgroup G) :
    FreeAbelianGroup (Subgroup G) :=
  FreeAbelianGroup.of U - moebiusSubgroupSum G (cyclicSubgroupSum G (FreeAbelianGroup.of U))

end NumberField
