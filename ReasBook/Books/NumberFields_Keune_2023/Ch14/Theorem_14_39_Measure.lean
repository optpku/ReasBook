/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Lattice

@[expose] public noncomputable section
universe u v w z
namespace NumberField.NFHasse
open NFGlobal AddSubgroup
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} {B : Type v} {X : Type w} {G : Type z} [AddCommGroup A] [AddCommGroup B]
  [Fintype X] [CommGroup G] [Fintype G] [MulAction G X]

set_option maxHeartbeats 1600000 in
lemma measure {Y : Type*} [Fintype Y] [MulAction G Y]
    (R : G → A →+ A) (σ : G) (hm : ∀ g h a, R (g * h) a = R g (R h a))
    (p : A × ℤ →+ (X → ℤ))
    (he : ∀ g (b : A × ℤ), p (R g b.1, b.2) = act g (p b))
    (i : (Y → ℤ) →+ A × ℤ) (hi : Function.Injective i)
    (hi0 : ∀ a, p (i a) = 0) (hf : i.range.relIndex p.ker ≠ 0)
    (hiG : ∀ g a, (R g (i a).1, (i a).2) = i (act g a))
    (n : ℕ) (hn : n ≠ 0)
    (y : (X → ℤ) →+ A × ℤ) (hy : ∀ a, p (y a) = n • a)
    (hx : size (gap (X := X) σ) (total G) = 1)
    (hy' : size (gap (X := Y) σ) (total G) = 1)
    (hD : size (R σ - AddMonoidHom.id _) (∑ g, R g) = 1) :
    size (∑ g, R g) (R σ - AddMonoidHom.id _) * Fintype.card G =
      size (total (X := X) G) (gap σ) * size (total (X := Y) G) (gap σ) := by
  let S (g : G) := (R g).prodMap (AddMonoidHom.id ℤ)
  obtain ⟨l,hl,hlp⟩ := lift_basis S (fun g h b => Prod.ext (hm g h b.1) rfl) p he n y hy
  obtain ⟨hj,hjf⟩ := assemble i p l hi hi0 hf _ (mul_ne_zero Fintype.card_pos.ne' hn) hlp
  let j := i.coprod l
  let d := (gap (X := Y) σ).prodMap (gap (X := X) σ)
  let t := (total (X := Y) G).prodMap (total (X := X) G)
  let D := R σ - AddMonoidHom.id _
  let N := ∑ g, R g
  let D' := D.prodMap (0 : ℤ →+ ℤ)
  let N' := N.prodMap (nsmulAddMonoidHom (α := ℤ) (Fintype.card G))
  have hjG (g : G) (b : (Y → ℤ) × (X → ℤ)) :
      S g (j b) = j (act g b.1,act g b.2) := by
    change S g (i b.1 + l b.2) = i (act g b.1) + l (act g b.2)
    rw [map_add,hl,show S g (i b.1) = _ from hiG g b.1]
  have hD' (a : A × ℤ) : D' a = S σ a - a := Prod.ext rfl (sub_self _).symm
  have hN' (a : A × ℤ) : N' a = ∑ g, S g a := by
    apply Prod.ext
    · change (∑ g,R g) a.1 = _
      rw [AddMonoidHom.finsetSum_apply,Prod.fst_sum]
      rfl
    · change Fintype.card G • a.2 = _
      rw [Prod.snd_sum]
      simp [S]
  have fix (a) : S σ (N' a) = N' a := by
    rw [hN',map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g => Prod.ext (hm σ g a.1).symm rfl
  have hh := transfer D' N' d t j hj hjf
    (by
      intro b
      rw [hD',hjG,← map_sub]
      rfl)
    (by
      intro b
      rw [hN']
      simp_rw [hjG]
      rw [← map_sum]
      congr 1
      apply Prod.ext <;> simp [t,total,AddMonoidHom.finsetSum_apply,Prod.fst_sum,Prod.snd_sum])
    (by
      intro b
      rw [hD',map_sub,sub_eq_zero,hN',hN']
      exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun g => Prod.ext (hm g σ b.1).symm rfl)
    (by intro b;rw [hD',fix,sub_self])
    (by unfold d t;rw [pairs,hy',hx,one_mul])
  obtain ⟨h1,h2⟩ := extra D N (Fintype.card G) Fintype.card_pos.ne'
  have h := hh.2
  unfold D' N' at h
  rw [h1,h2,show size D N = 1 from hD,mul_one] at h
  rw [h]
  unfold t d
  rw [pairs,mul_comm]

end NumberField.NFHasse
