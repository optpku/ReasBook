/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open Subgroup
variable {A : Type u} [CommGroup A]

lemma decompose_index (W B : Subgroup A) :
    W.index = W.relIndex B * (W ⊔ B).index := by
  rw [← relIndex_sup_left B W,relIndex_mul_index le_sup_left]

lemma tower (U V K : Subgroup A) (h : V ≤ K) (hu : U ⊓ K ≤ V) :
    U.relIndex K = U.relIndex V * V.relIndex K := by
  have he : U ⊓ K = U ⊓ V := le_antisymm (le_inf inf_le_left hu) (inf_le_inf_left _ h)
  rw [← inf_relIndex_right U K,he,← relIndex_mul_relIndex (U ⊓ V) V K (inf_le_right : U ⊓ V ≤ V) h,
    inf_relIndex_right]

set_option maxHeartbeats 1200000 in
lemma compare_index (D N : A →* A) (W U : Subgroup A) (n : ℕ)
    (hw : W.index ≠ 0) (hu : U.index = W.index * n)
    (hd : D.range = N.ker) (hn : N.range ≤ D.ker)
    (hdu : W.comap D = U ⊔ D.ker) (hnu : U.comap N = W ⊔ N.ker)
    (hit : U ⊓ D.ker ≤ N.range) : N.range.relIndex D.ker = n := by
  have h₁ := decompose_index W N.ker
  rw [← hnu,index_comap,← hd,← index_comap W D,hdu] at h₁
  have h₂ := decompose_index U D.ker
  rw [tower U N.range D.ker hn hit] at h₂
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hw)
  rw [← hu,h₂]

  rw [h₁]
  ac_rfl

end NFLocal
