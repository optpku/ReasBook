/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Herbrand
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Monotone.Defs

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

section Chain

variable {G : Type u} [Group G]

def IsChainJump (V : ℤ → Subgroup G) (t : ℤ) : Prop :=
  -1 ≤ t ∧ (∀ i : ℤ, -1 ≤ i → i ≤ t → V i = ⊤) ∧ (∀ i : ℤ, t + 1 ≤ i → V i = ⊥)

structure ChainJump (V : ℤ → Subgroup G) where

  index : ℤ

  index_ge : -1 ≤ index

  isTopOn : ∀ i : ℤ, -1 ≤ i → i ≤ index → V i = ⊤

  isBotOn : ∀ i : ℤ, index + 1 ≤ i → V i = ⊥

theorem ChainJump.isChainJump {V : ℤ → Subgroup G} (J : ChainJump V) : IsChainJump V J.index :=
  ⟨J.index_ge, J.isTopOn, J.isBotOn⟩

def ChainJump.ofIsChainJump {V : ℤ → Subgroup G} {t : ℤ} (ht : IsChainJump V t) : ChainJump V where
  index := t
  index_ge := ht.1
  isTopOn := ht.2.1
  isBotOn := ht.2.2

def chainJump (V : ℤ → Subgroup G) : ℤ := sInf {t : ℤ | IsChainJump V t}

end Chain

end Ramification

end NumberField
