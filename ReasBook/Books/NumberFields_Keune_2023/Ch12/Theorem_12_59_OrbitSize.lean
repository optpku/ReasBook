/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Orbits

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
open AddSubgroup

def collect (p : X → Y) : (X → ℤ) →+ (Y → ℤ) where
  toFun f := ∑ x, f x • Pi.single (p x) (1:ℤ)
  map_zero' := by simp
  map_add' := by intros;simp [add_smul,Finset.sum_add_distrib]

set_option maxHeartbeats 1200000 in
lemma on_orbits (p : X → Y) (hp : Function.Surjective p)
    (S : Y → Prop) [DecidablePred S] (d n : (X → ℤ) →+ (X → ℤ))
    (hker : d.ker = (pull p).range)
    (hd : ∀ a b, p a = p b → Pi.single a (1 : ℤ) - Pi.single b 1 ∈ d.range)
    (hn : ∀ a, n (Pi.single a 1) =
      pull p (weigh (fun b => if S b then 2 else 1) (Pi.single (p a) 1))) :
    size d n = 1 ∧ size n d = 2 ^ Nat.card {y // S y} := by
  let w := weigh (fun b => if S b then 2 else 1)
  have hj : Function.Injective (pull p) := fun _ _ h => funext (fun b => by
    obtain ⟨x,rfl⟩ := hp b;exact congrFun h x)
  have hw : Function.Injective w := by
    intro a b h
    ext y
    have h' := congrFun h y
    by_cases hy : S y <;> simp [w,weigh,hy] at h' <;> omega
  have he (a) : n a = pull p (w (collect p a)) := by
    rw [push_single n a]
    simp only [collect,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_zsmul,hn,w]
  choose s hs using hp
  let l : (Y → ℤ) →+ (X → ℤ) := collect s
  have hl (b) : l (Pi.single b 1) = Pi.single (s b) 1 := by simp [l,collect,Pi.single_apply]
  constructor
  · have hd' : n.ker ≤ d.range := by
      intro a ha
      have hx : collect p a = 0 := hw (hj (by rw [← he,show n a = 0 from ha,map_zero,map_zero]))
      have h : a - l (collect p a) ∈ d.range := by
        have hh := push_single (AddMonoidHom.id (X → ℤ)) a
        change a = ∑ x, a x • Pi.single x 1 at hh

        have ht : l (collect p a) = ∑ x, a x • Pi.single (s (p x)) 1 := by
          change l (∑ x, a x • Pi.single (p x) 1) = _
          simp only [map_sum,map_zsmul,hl]
        rw [ht]
        nth_rw 1 [hh]
        rw [← Finset.sum_sub_distrib]
        exact d.range.sum_mem (fun x _ => by rw [← smul_sub];exact d.range.zsmul_mem (hd _ _ (hs _).symm) _)
      simpa [hx] using h
    exact relIndex_eq_one.mpr hd'
  · have hl' (b) : collect p (l b) = b := by
      rw [push_single l b,map_sum]
      simp only [map_zsmul,hl]
      have h (y : Y) : collect p (Pi.single (s y) 1) = Pi.single y 1 := by
        simp [collect,Pi.single_apply, hs]
      simp_rw [h]
      exact (push_single (AddMonoidHom.id _) b).symm
    have hr : n.range = w.range.map (pull p) := by
      apply le_antisymm
      · rintro _ ⟨a,rfl⟩;exact ⟨_,⟨_,rfl⟩,(he a).symm⟩
      · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩;exact ⟨l a,by rw [he,hl']⟩
    unfold size
    rw [hker,hr,← index_comap,comap_map_eq_self_of_injective hj]
    exact weigh_index S

end NFGlobal
