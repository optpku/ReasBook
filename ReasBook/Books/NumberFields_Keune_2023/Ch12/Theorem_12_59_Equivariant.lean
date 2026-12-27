/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Count
public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Sign
public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Ratio

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
open AddSubgroup

variable {G : Type w} [CommGroup G] [Fintype G] [MulAction G X]

set_option maxHeartbeats 1200000 in
lemma lattice_act {U : Type*} [AddCommGroup U] (a : X → U)
    (g : G) (r : U →+ U) (ha : ∀ x, a (g • x) = r (a x)) (c : X → ℤ) :
    lattice a (act g c) = (r (lattice a c).1,(lattice a c).2) := by
  change (∑ x,c (g⁻¹ • x) • a x, ∑ x,c (g⁻¹ • x)) = (r (∑ x,c x • a x),∑ x,c x)
  rw [map_sum]
  apply Prod.ext
  · exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun x => by
      change c (g⁻¹ • x) • a x = r (c (g⁻¹ • x) • a (g⁻¹ • x))
      rw [map_zsmul,← ha,smul_inv_smul])
  · exact Equiv.sum_comp (MulAction.toPerm g⁻¹) c

set_option maxHeartbeats 1200000 in
lemma lattice_formula {H : Type w} [CommGroup H] [Fintype H] (e : H ≃* G)
    {R : Type} [CommRing R] (A : Rep.{u} R H) (σ : H) (a : X → A.V)
    (ha : ∀ (g : H) x, a (e g • x) = A.ρ g (a x))
    (hi : Function.Injective (lattice a)) (hf : (lattice a).range.index ≠ 0)
    (ht : size (gap (X := X) (e σ)) (total G) = 1)
    (hpos : 0 < size (total (X := X) G) (gap (e σ))) :
    Rep.FiniteCyclicGroup.herbrandQuotient A σ = (Fintype.card H : ℚ) /
      size (total (X := X) G) (gap (e σ)) := by
  have h (g : H) (c : X → ℤ) := lattice_act a (e g) (A.ρ g).toAddMonoidHom (ha g) c
  refine formula A σ _ _ (lattice a) hi hf ?_ ?_ ht hpos
  · intro c
    rw [gap,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,map_sub,h]
    exact Prod.ext rfl (sub_self _).symm
  · intro c
    rw [total,AddMonoidHom.finsetSum_apply,← Equiv.sum_comp e.toEquiv (fun g => act g c),map_sum]
    change _ = ∑ g : H, lattice a (act (e g) c)
    simp only [h]
    apply Prod.ext
    · change A.norm.hom (lattice a c).1 = _
      rw [Rep.norm_apply,Representation.norm,LinearMap.sum_apply]
      simp [Prod.fst_sum]
    · simp [Prod.snd_sum]

end NFGlobal
