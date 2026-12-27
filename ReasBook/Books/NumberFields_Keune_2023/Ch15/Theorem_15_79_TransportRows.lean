/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_79_Quotients
public import NumberFields_Keune_2023.Ch15.Theorem_15_79_Compare

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSequence
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFLocal NFIndex MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
lemma transfer {A B C X Y Z : Type u} [Group A] [Group B] [Group C] [Group X] [Group Y] [Group Z]
    (f : A →* B) (g : B →* C) (e : A ≃* X) (u : B ≃* Y) (v : C ≃* Z)
    (hf : Function.Injective f) (hex : f.range = g.ker) (hg : Function.Surjective g) :
    ∃ (i : X →* Y) (j : Y →* Z), Function.Injective i ∧ i.range = j.ker ∧ Function.Surjective j ∧
      (∀ a, i (e a) = u (f a)) ∧ (∀ b, j (u b) = v (g b)) := by
  let i := u.toMonoidHom.comp (f.comp e.symm.toMonoidHom)
  let j := v.toMonoidHom.comp (g.comp u.symm.toMonoidHom)
  have hi (a) : i (e a) = u (f a) := by simp [i]
  have hj (b) : j (u b) = v (g b) := by simp [j]
  refine ⟨i,j,u.injective.comp (hf.comp e.symm.injective),?_,
    v.surjective.comp (hg.comp u.symm.surjective),hi,hj⟩
  ext y
  obtain ⟨b,rfl⟩ := u.surjective y
  rw [MonoidHom.mem_ker,hj,← map_one v,v.injective.eq_iff,← MonoidHom.mem_ker,← hex]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [hi] at hx
    exact ⟨a,u.injective hx⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,hi a⟩

end NumberField.NFSequence
