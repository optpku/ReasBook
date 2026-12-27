/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Permutation

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
open AddSubgroup

variable {G : Type w} [CommGroup G] [Fintype G] [MulAction G X]

set_option maxHeartbeats 1200000 in
lemma total_single (p : X → Y) (ho : ∀ x y, p x = p y ↔ ∃ g : G, g • x = y)
    (S : Y → Prop) [DecidablePred S]
    (hs : ∀ a, Nat.card (MulAction.stabilizer G a) = if S (p a) then 2 else 1)
    (a : X) : total G (Pi.single a 1) =
      pull p (weigh (fun b => if S b then 2 else 1) (Pi.single (p a) 1)) := by
  classical
  ext b
  rw [total,AddMonoidHom.finsetSum_apply,Finset.sum_apply]
  simp_rw [act_one,Pi.single_apply]
  change _ = ((if S (p b) then 2 else 1 : ℕ) : ℤ) * (Pi.single (p a) 1 : Y → ℤ) (p b)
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
lemma perm_size (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ)
    (p : X → Y) (hp : Function.Surjective p)
    (ho : ∀ x y, p x = p y ↔ ∃ g : G,g • x = y)
    (S : Y → Prop) [DecidablePred S]
    (hs : ∀ a, Nat.card (MulAction.stabilizer G a) = if S (p a) then 2 else 1) :
    size (gap (X := X) σ) (total G) = 1 ∧
    size (total (X := X) G) (gap σ) = 2 ^ Nat.card {y // S y} := by
  refine on_orbits p hp S _ _ (gap_kernel σ hσ p hp ho) ?_ (total_single p ho S hs)
  intro a b h
  obtain ⟨g,rfl⟩ := (ho b a).mp h.symm
  exact gap_range σ hσ g b

end NFGlobal
