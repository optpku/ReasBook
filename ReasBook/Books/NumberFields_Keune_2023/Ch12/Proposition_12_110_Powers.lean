/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
universe u v w
namespace NFMeta
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Finset
variable {p q s : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {V : Type w}
    [AddCommGroup V] [Module R V]

abbrev Punct (p : ℕ) := {a : ZMod p // a ≠ 0}

lemma punct_card : Fintype.card (Punct p) = p-1 := by
  simp [Punct,Fintype.card_subtype_compl,ZMod.card]

set_option maxHeartbeats 1200000 in
def powers {g : ZMod p} (hg : IsPrimitiveRoot g (p - 1)) (hs : s * q = p - 1) :
    Fin s × Fin q ≃ Punct p := by
  let f := (Equiv.prodComm (Fin s) (Fin q)).trans
    (finProdFinEquiv.trans (finCongr ((Nat.mul_comm q s).trans hs)))
  let a (i : Fin (p-1)) : Punct p :=
    ⟨g^i.val,pow_ne_zero _ (hg.ne_zero (by have := (Fact.out : p.Prime).two_le;omega))⟩
  have ha : Function.Injective a := fun i j h => Fin.ext (hg.pow_inj i.isLt j.isLt (congrArg Subtype.val h))
  exact f.trans (Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ha,by rw [Fintype.card_fin,punct_card]⟩))

lemma powers_apply {g : ZMod p} (hg : IsPrimitiveRoot g (p - 1)) (hs : s * q = p - 1)
    (j : Fin s) (k : Fin q) :
    (powers hg hs (j,k)).val = (g^s)^k.val * g^j.val := by
  change g^(j.val+s*k.val) = _
  rw [pow_add,pow_mul,mul_comm]

end NFMeta
