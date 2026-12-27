/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Product
public import NumberFields_Keune_2023.Ch12.Proposition_12_32_Herbrand

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

open CategoryTheory LinearMap Rep.FiniteCyclicGroup
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1200000 in
lemma hom_size (S : ShortComplex (ModuleCat.{u} R)) (D N : S.X₂ →+ S.X₂)
    (hf : ∀ x, (∃ y, S.f y = x) ↔ x ∈ D.range)
    (hg : ∀ x, S.g x = 0 ↔ x ∈ N.ker) : Nat.card S.homology = size D N := by
  let k := ker S.g.hom
  let r := range S.moduleCatToCycles
  have he : Nat.card S.homology = Nat.card (↥k ⧸ r) :=
    Nat.card_congr S.moduleCatHomologyIso.toLinearEquiv.toEquiv
  have hk : N.ker = k.toAddSubgroup := by ext x;exact (hg x).symm
  have hr : r.toAddSubgroup = D.range.addSubgroupOf k.toAddSubgroup := by
    ext x
    change (∃ y,S.moduleCatToCycles y = x) ↔ x.val ∈ D.range
    rw [← hf]
    exact ⟨fun ⟨a,h⟩ => ⟨a,congrArg Subtype.val h⟩,fun ⟨a,h⟩ => ⟨a,Subtype.ext h⟩⟩
  unfold size
  rw [hk,he]
  exact congrArg AddSubgroup.index hr

variable {G : Type v} [CommGroup G] [Fintype G] (A : Rep.{u} R G) (g : G)
def diff : A.V →+ A.V := (A.ρ g - LinearMap.id).toAddMonoidHom
def norm : A.V →+ A.V := A.norm.hom.toLinearMap.toAddMonoidHom

lemma ratio : herbrandQuotient A g =
    (size (diff A g) (norm A) : ℚ) / size (norm A) (diff A g) := by
  unfold herbrandQuotient
  rw [hom_size (subCompNormHomUniform A g) (diff A g) (norm A) (fun _ => Iff.rfl) (fun _ => Iff.rfl),
    hom_size (normHomCompSubUniform A g) (norm A) (diff A g) (fun _ => Iff.rfl) (fun _ => Iff.rfl)]

set_option maxHeartbeats 1200000 in
lemma formula {X : Type w} [AddCommGroup X] (d n : X →+ X)
    (i : X →+ A.V × ℤ) (hi : Function.Injective i) (hf : i.range.index ≠ 0)
    (hd : ∀ x, (diff A g (i x).1, (0 : ℤ)) = i (d x))
    (hn : ∀ x, (norm A (i x).1, Fintype.card G • (i x).2) = i (n x))
    (ht : size d n = 1) (hpos : 0 < size n d) :
    herbrandQuotient A g = (Fintype.card G : ℚ) / size n d := by
  let D := (diff A g).prodMap (0 : ℤ →+ ℤ)
  let N := (norm A).prodMap (nsmulAddMonoidHom (α := ℤ) (Fintype.card G))
  have he := transfer D N d n i hi hf hd hn
    (fun x => Prod.ext ((subCompNormHomUniform A g).moduleCat_zero_apply x.1) (nsmul_zero (Fintype.card G) : Fintype.card G • (0 : ℤ) = 0))
    (fun x => Prod.ext ((normHomCompSubUniform A g).moduleCat_zero_apply x.1) rfl) ht
  obtain ⟨h,k⟩ := extra (diff A g) (norm A) (Fintype.card G) Fintype.card_pos.ne'
  unfold D N at he
  rw [h,k] at he
  have hx : size (norm A) (diff A g) ≠ 0 := left_ne_zero_of_mul
    (he.2.trans_ne (mul_ne_zero hpos.ne' he.1))
  rw [ratio,div_eq_div_iff (by exact_mod_cast hx) (by exact_mod_cast hpos.ne'),mul_comm,
    mul_comm (Fintype.card G : ℚ)]
  exact_mod_cast he.2.symm

end NFGlobal
