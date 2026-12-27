/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Count
public import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section
universe u v w
namespace NumberField.NFHasse
open NFGlobal AddSubgroup
set_option backward.isDefEq.respectTransparency false
variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

set_option maxHeartbeats 1200000 in
lemma weight_index (r : Y → ℕ) (hr : ∀ y, 0 < r y) :
    (weigh r).range.index = ∏ y, r y := by
  letI : ∀ y, NeZero (r y) := fun y => ⟨(hr y).ne'⟩
  let f : (Y → ℤ) →+ (∀ y, ZMod (r y)) :=
    { toFun := fun a y => (a y : ZMod (r y))
      map_zero' := by ext;simp
      map_add' := by intros;ext;simp }
  have hs : Function.Surjective f := by
    intro g
    refine ⟨fun y => ((g y).val : ℤ),?_⟩
    funext y
    simp [f]
  have h : (weigh r).range = f.ker := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      change f _ = 0
      funext y
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ (b y))
    · intro ha
      refine ⟨fun y => a y / (r y : ℤ),?_⟩
      funext y
      have ht := congrFun (show f a = 0 from ha) y
      have hd : (r y : ℤ) ∣ a y := (ZMod.intCast_zmod_eq_zero_iff_dvd (a y) (r y)).mp ht
      exact Int.mul_ediv_cancel' hd
  rw [h]
  refine (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv).trans ?_
  simp [Nat.card_eq_fintype_card,Fintype.card_pi,ZMod.card]

set_option maxHeartbeats 1200000 in
lemma weighted_orbits (p : X → Y) (hp : Function.Surjective p)
    (r : Y → ℕ) (hr : ∀ y, 0 < r y) (d n : (X → ℤ) →+ (X → ℤ))
    (hker : d.ker = (pull p).range)
    (hd : ∀ a b, p a = p b → Pi.single a (1 : ℤ) - Pi.single b 1 ∈ d.range)
    (hn : ∀ a, n (Pi.single a 1) =
      pull p (weigh r (Pi.single (p a) 1))) :
    size d n = 1 ∧ size n d = ∏ y, r y := by
  let w := weigh r
  have hj : Function.Injective (pull p) := fun _ _ h => funext (fun b => by
    obtain ⟨x,rfl⟩ := hp b;exact congrFun h x)
  have hw : Function.Injective w := by
    intro a b h
    ext y
    have h' := congrFun h y
    exact mul_left_cancel₀ (show (r y : ℤ) ≠ 0 by exact_mod_cast (hr y).ne') h'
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
    have hnr : n.range = w.range.map (pull p) := by
      apply le_antisymm
      · rintro _ ⟨a,rfl⟩;exact ⟨_,⟨_,rfl⟩,(he a).symm⟩
      · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩;exact ⟨l a,by rw [he,hl']⟩
    unfold size
    rw [hker,hnr,← index_comap,comap_map_eq_self_of_injective hj]
    exact weight_index r hr

variable {G : Type w} [CommGroup G] [Fintype G] [MulAction G X]

set_option maxHeartbeats 1200000 in
lemma weighted_single (p : X → Y) (ho : ∀ x y, p x = p y ↔ ∃ g : G, g • x = y)
    (r : Y → ℕ) (hr : ∀ y, 0 < r y)
    (hs : ∀ a, Nat.card (MulAction.stabilizer G a) = r (p a))
    (a : X) : total G (Pi.single a 1) =
      pull p (weigh r (Pi.single (p a) 1)) := by
  classical
  ext b
  rw [total,AddMonoidHom.finsetSum_apply,Finset.sum_apply]
  simp_rw [act_one,Pi.single_apply]
  change _ = ((r (p b) : ℕ) : ℤ) * (Pi.single (p a) 1 : Y → ℤ) (p b)
  by_cases h : p a = p b
  · obtain ⟨g,rfl⟩ := (ho a b).mp h
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    simp only [show ∀ i, Equiv.mulLeft g i = g * i from fun _ => rfl,mul_smul, (MulAction.injective g).eq_iff,← h,Pi.single_eq_same,mul_one]
    have he : (∑ i : G,if a = i • a then (1:ℤ) else 0) =
        (Nat.card (MulAction.stabilizer G a) : ℤ) := by
      rw [Finset.sum_boole,Nat.card_eq_fintype_card]
      congr 1
      rw [show Fintype.card (MulAction.stabilizer G a) =
        Fintype.card {i : G // i • a = a} from Fintype.card_congr (Equiv.refl _),
        Fintype.card_subtype]
      simp [eq_comm]
    rw [he,hs]
  · have he (g : G) : b ≠ g • a := fun e => h ((ho _ _).mpr ⟨g,e.symm⟩)
    simp [he,Ne.symm h]

set_option maxHeartbeats 1200000 in
lemma weighted_size (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ)
    (p : X → Y) (hp : Function.Surjective p)
    (ho : ∀ x y, p x = p y ↔ ∃ g : G,g • x = y)
    (r : Y → ℕ) (hr : ∀ y, 0 < r y)
    (hs : ∀ a, Nat.card (MulAction.stabilizer G a) = r (p a)) :
    size (gap (X := X) σ) (total G) = 1 ∧
    size (total (X := X) G) (gap σ) = ∏ y, r y := by
  refine weighted_orbits p hp r hr _ _ (gap_kernel σ hσ p hp ho) ?_ (weighted_single p ho r hr hs)
  intro a b h
  obtain ⟨g,rfl⟩ := (ho b a).mp h.symm
  exact gap_range σ hσ g b

end NumberField.NFHasse
