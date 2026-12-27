/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Index
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

open AddSubgroup
variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
set_option maxHeartbeats 1200000 in
lemma pairs (D N : A →+ A) (d n : B →+ B) :
    size (D.prodMap d) (N.prodMap n) = size D N * size d n := by
  have he : (D.prodMap d).range = D.range.prod d.range := by
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,rfl⟩;exact ⟨⟨y,rfl⟩,z,rfl⟩
    · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩;exact ⟨(y,z),Prod.ext hy hz⟩
  let f := N.ker.subtype.prodMap n.ker.subtype
  have hk : (N.prodMap n).ker = f.range := by
    ext x
    constructor
    · intro h
      change (N x.1,n x.2) = (0,0) at h
      exact ⟨(⟨_,congrArg Prod.fst h⟩,⟨_,congrArg Prod.snd h⟩),rfl⟩
    · rintro ⟨⟨y,z⟩,rfl⟩;exact Prod.ext y.property z.property
  unfold size
  rw [he,hk,← index_comap]
  change ((D.range.addSubgroupOf N.ker).prod (d.range.addSubgroupOf n.ker)).index = _
  rw [index_prod];rfl

set_option maxHeartbeats 1200000 in
lemma extra (D N : A →+ A) (n : ℕ) (hn : n ≠ 0) :
    size (D.prodMap (0 : ℤ →+ ℤ)) (N.prodMap (nsmulAddMonoidHom (α := ℤ) n)) = size D N ∧
    size (N.prodMap (nsmulAddMonoidHom (α := ℤ) n)) (D.prodMap (0 : ℤ →+ ℤ)) =
      size N D * n := by
  let f := nsmulAddMonoidHom (α := ℤ) n
  have hf : f.ker = ⊥ := by
    ext x
    change n • x = 0 ↔ x = 0
    simp [hn]
  have he : size (0 : ℤ →+ ℤ) f = 1 := by simp [size,hf]
  have hk : size f (0 : ℤ →+ ℤ) = n := by
    have hr : f.range = zmultiples (n:ℤ) := by
      ext x
      simp only [AddMonoidHom.mem_range,mem_zmultiples_iff,f,nsmulAddMonoidHom_apply,Int.nsmul_eq_mul,smul_eq_mul]
      simp [mul_comm]
    simp [size,hr]
  rw [pairs,pairs,he,hk,mul_one]
  exact ⟨rfl,rfl⟩

end NFGlobal
