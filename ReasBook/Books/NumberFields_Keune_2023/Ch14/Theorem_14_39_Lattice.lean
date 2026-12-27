/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Weights
public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Equivariant

@[expose] public noncomputable section
universe u v w
namespace NumberField.NFHasse
open NFGlobal AddSubgroup
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} {B : Type v} {X : Type w} [AddCommGroup A] [AddCommGroup B] [Fintype X]

set_option maxHeartbeats 1400000 in
lemma assemble (i : A →+ B) (p : B →+ (X → ℤ)) (l : (X → ℤ) →+ B)
    (hi : Function.Injective i) (hi0 : ∀ a, p (i a) = 0)
    (hf : i.range.relIndex p.ker ≠ 0) (n : ℕ) (hn : n ≠ 0)
    (hl : ∀ a, p (l a) = n • a) :
    Function.Injective (i.coprod l) ∧ (i.coprod l).range.index ≠ 0 := by
  let j := i.coprod l
  have hp (x : A × (X → ℤ)) : p (j x) = n • x.2 := by
    rw [show j x = i x.1 + l x.2 from rfl,map_add,hi0,zero_add,hl]
  constructor
  · intro a b h
    have he : a.2 = b.2 := by
      have ha := congrArg p (show j a = j b from h)
      rw [hp,hp] at ha
      funext x
      have hb := congrFun ha x
      rw [Pi.smul_apply,Pi.smul_apply,Int.nsmul_eq_mul,Int.nsmul_eq_mul] at hb
      exact mul_left_cancel₀ (by exact_mod_cast hn : (n:ℤ) ≠ 0) hb
    rw [AddMonoidHom.coprod_apply,AddMonoidHom.coprod_apply,he] at h
    exact Prod.ext (hi (add_right_cancel h)) he
  · have hmap : j.range.map p = (nsmulAddMonoidHom (α := X → ℤ) n).range := by
      ext y
      constructor
      · rintro ⟨_,⟨a,rfl⟩,rfl⟩
        exact ⟨a.2,(hp a).symm⟩
      · rintro ⟨x,rfl⟩
        exact ⟨j (0,x),⟨_,rfl⟩,hp (0,x)⟩
    have hm : (j.range ⊔ p.ker).index ≠ 0 := by
      have he : (j.range.map p).index ≠ 0 := by
        rw [hmap,index_range_nsmul]
        exact pow_ne_zero _ hn
      rw [index_map] at he
      exact left_ne_zero_of_mul he
    have hle : i.range ≤ j.range := by
      rintro _ ⟨a,rfl⟩
      exact ⟨(a,0),by simp [j]⟩
    have hr : j.range.relIndex p.ker ≠ 0 :=
      ne_zero_of_dvd_ne_zero hf (relIndex_dvd_of_le_left _ hle)
    change j.range.index ≠ 0
    rw [← relIndex_mul_index (show j.range ≤ j.range ⊔ p.ker from le_sup_left),
      relIndex_sup_left]
    exact mul_ne_zero hr hm

variable {G : Type u} [CommGroup G] [Fintype G] [MulAction G X]

set_option maxHeartbeats 1400000 in
lemma lift_basis (R : G → B →+ B)
    (hm : ∀ g h b, R (g * h) b = R g (R h b))
    (p : B →+ (X → ℤ)) (he : ∀ g b, p (R g b) = act g (p b))
    (n : ℕ)
    (y : (X → ℤ) →+ B) (hy : ∀ a, p (y a) = n • a) :
    ∃ l : (X → ℤ) →+ B, (∀ g a, R g (l a) = l (act g a)) ∧
      ∀ a, p (l a) = (Fintype.card G * n) • a := by
  let l := ∑ g : G, (R g).comp (y.comp (act g⁻¹))
  have hl (a) : l a = ∑ g : G, R g (y (act g⁻¹ a)) := by
    simp [l,AddMonoidHom.finsetSum_apply]
  have mul (g h : G) (a : X → ℤ) : act g (act h a) = act (g*h) a := by
    funext x
    simp [act,mul_smul]
  refine ⟨l,?_,?_⟩
  · intro g a
    rw [hl,hl,map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
    change R g (R h (y (act h⁻¹ a))) = R (g*h) (y (act (g*h)⁻¹ (act g a)))
    rw [← hm,mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  · intro a
    rw [hl,map_sum]
    simp only [he,hy,map_nsmul,mul,mul_inv_cancel]
    have ho : act (1:G) a = a := by ext;simp [act]
    rw [ho,Finset.sum_const,Finset.card_univ,mul_smul]

end NumberField.NFHasse
