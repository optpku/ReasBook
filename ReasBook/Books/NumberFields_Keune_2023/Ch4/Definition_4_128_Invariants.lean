/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

noncomputable section

universe u

namespace CommGroup

structure GroupInvariants (G : Type u) [CommGroup G] [Finite G] where

  k : ℕ

  d : Fin k → ℕ

  d_pos : ∀ i, 1 < d i

  d_chain : ∀ (i : Fin k) (hi : i.val + 1 < k), d ⟨i.val + 1, hi⟩ ∣ d i

  d_last_ne_one : ∀ h : 0 < k, d ⟨k - 1, Nat.pred_lt h.ne'⟩ ≠ 1

def IsGroupInvariants (G : Type u) [CommGroup G] [Finite G] (c : GroupInvariants G) : Prop :=
  Nonempty (G ≃* ((i : Fin c.k) → Multiplicative (ZMod (c.d i))))

end CommGroup

namespace CommGroup.GroupInvariants

def ofDecomposition (G : Type u) [CommGroup G] [Finite G] (k : ℕ) (d : Fin k → ℕ)
    (d_pos : ∀ i, 1 < d i)
    (d_chain : ∀ (i : Fin k) (hi : i.val + 1 < k), d ⟨i.val + 1, hi⟩ ∣ d i)
    (d_last_ne_one : ∀ h : 0 < k, d ⟨k - 1, Nat.pred_lt h.ne'⟩ ≠ 1) :
    GroupInvariants G :=
  ⟨k, d, d_pos, d_chain, d_last_ne_one⟩

end CommGroup.GroupInvariants
