/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

open AddSubgroup
variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

def size (D N : A →+ A) := D.range.relIndex N.ker

set_option maxHeartbeats 1200000 in
lemma scaling (D N : B →+ B) (d n : A →+ A) (i : A →+ B)
    (hi : Function.Injective i) (hd : ∀ x, D (i x) = i (d x))
    (hn : ∀ x, N (i x) = i (n x)) (hz : ∀ x, N (D x) = 0) :
    i.range.index * size D N =
      size d n * (i.range.relIndex D.ker * i.range.relIndex N.ker) := by
  have he : i.range.map D = d.range.map i := by
    rw [← AddMonoidHom.range_comp,← AddMonoidHom.range_comp]
    exact congrArg AddMonoidHom.range (AddMonoidHom.ext hd)
  have hk : i.range ⊓ N.ker = n.ker.map i := by
    ext x
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,hi ((hn x).symm.trans ((show N (i x) = 0 from hx).trans (map_zero i).symm)),rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,rfl⟩,(hn x).trans (by rw [show n x = 0 from hx,map_zero])⟩
  have h₁ : D.range ≤ N.ker := by rintro _ ⟨x,rfl⟩;exact hz x
  have h₂ := relIndex_mul_relIndex _ _ _ ((i.range).map_le_range D) h₁
  have h₃ := relIndex_mul_relIndex _ _ _
    (show i.range.map D ≤ i.range ⊓ N.ker by
      rw [he,hk]
      apply map_mono
      rintro _ ⟨x,rfl⟩
      exact hi ((hn _).symm.trans (by rw [← hd,hz,map_zero]))) (inf_le_right : i.range ⊓ N.ker ≤ N.ker)
  have h := h₂.trans h₃.symm
  have htop : (i.range.map D).relIndex D.range = (i.range ⊔ D.ker).index := by
    rw [← index_comap,comap_map_eq]
  rw [htop,inf_relIndex_right,he,hk,relIndex_map_map_of_injective _ _ hi] at h
  have ht := relIndex_mul_index (le_sup_left : i.range ≤ i.range ⊔ D.ker)
  rw [relIndex_sup_left] at ht
  unfold size
  rw [← ht,mul_assoc,h]
  ac_rfl

set_option maxHeartbeats 1200000 in
lemma transfer (D N : B →+ B) (d n : A →+ A) (i : A →+ B)
    (hi : Function.Injective i) (hf : i.range.index ≠ 0)
    (hd : ∀ x, D (i x) = i (d x)) (hn : ∀ x, N (i x) = i (n x))
    (hz : ∀ x, N (D x) = 0) (hz' : ∀ x, D (N x) = 0)
    (ht : size d n = 1) :
    size D N ≠ 0 ∧ size N D = size n d * size D N := by
  have h := scaling D N d n i hi hd hn hz
  have k := scaling N D n d i hi hn hd hz'
  rw [ht,one_mul] at h
  constructor
  · intro he
    rw [he,mul_zero] at h
    exact (mul_ne_zero
      (ne_zero_of_dvd_ne_zero hf (relIndex_dvd_index_of_normal _ _))
      (ne_zero_of_dvd_ne_zero hf (relIndex_dvd_index_of_normal _ _))) h.symm
  · apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hf)
    rw [k,mul_comm (i.range.relIndex N.ker),← h]
    ac_rfl

end NFGlobal
