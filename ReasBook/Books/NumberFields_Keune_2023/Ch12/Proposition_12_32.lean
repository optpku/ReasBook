/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_32_Herbrand

/-! # Proposition 12.13 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace Rep.FiniteCyclicGroup

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G] (A : Rep.{v} R G) (g : G)

theorem card_homology_eq (hg : ∀ x, x ∈ Subgroup.zpowers g) [Finite A.V] :
    Nat.card (subCompNormHom A g).homology = Nat.card (normHomCompSub A g).homology := by
  have aux (S : ShortComplex (ModuleCat.{v} R)) :
      Nat.card S.homology * (Nat.card (LinearMap.range S.f.hom) *
        Nat.card (LinearMap.range S.g.hom)) = Nat.card S.X₂ := by
    let e : LinearMap.range S.moduleCatToCycles → LinearMap.range S.f.hom :=
      fun y => ⟨y.val.val, by
        obtain ⟨x, hx⟩ := y.property
        exact ⟨x, congrArg Subtype.val hx⟩⟩
    have he : Function.Bijective e := by
      constructor
      · intro x y h
        exact Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.range S.f.hom => (z : S.X₂)) h))
      · rintro ⟨_, x, rfl⟩
        exact ⟨⟨S.moduleCatToCycles x, ⟨x, rfl⟩⟩, rfl⟩
    have hr := Nat.card_congr (Equiv.ofBijective e he)
    have hh : Nat.card S.homology =
        Nat.card (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) :=
      Nat.card_congr S.moduleCatHomologyIso.toLinearEquiv.toEquiv
    have h₁ : Nat.card (LinearMap.range S.moduleCatToCycles) *
        Nat.card (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) =
        Nat.card (LinearMap.ker S.g.hom) :=
      (LinearMap.range S.moduleCatToCycles).toAddSubgroup.card_mul_index
    have h₂ : Nat.card (LinearMap.ker S.g.hom) *
        Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom) = Nat.card S.X₂ :=
      (LinearMap.ker S.g.hom).toAddSubgroup.card_mul_index
    rw [Nat.card_congr S.g.hom.quotKerEquivRange.toEquiv] at h₂
    rw [hh, ← hr, ← mul_assoc, mul_comm _ (Nat.card (LinearMap.range S.moduleCatToCycles)), h₁, h₂]
  let S := subCompNormHom A g
  let T := normHomCompSub A g
  have hs := aux S
  have ht := aux T
  change Nat.card S.homology * (Nat.card (LinearMap.range T.g.hom) *
    Nat.card (LinearMap.range T.f.hom)) = Nat.card T.X₂ at hs
  rw [mul_comm (Nat.card (LinearMap.range T.g.hom))] at hs
  letI : Finite T.X₂ := inferInstanceAs (Finite A.V)
  letI : Finite T.X₃ := inferInstanceAs (Finite A.V)
  have hp : 0 < Nat.card (LinearMap.range T.f.hom) *
      Nat.card (LinearMap.range T.g.hom) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hp (hs.trans ht.symm)

theorem herbrandQuotient_eq_one (hg : ∀ x, x ∈ Subgroup.zpowers g) [Finite A.V] :
    herbrandQuotient A g = 1 := by
  have aux (S : ShortComplex (ModuleCat.{v} R)) (h : Finite S.X₂) :
      Finite S.homology := by
    letI := h
    let e : S.homology ≃ (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) :=
      S.moduleCatHomologyIso.toLinearEquiv.toEquiv
    letI : Finite (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) :=
      Finite.of_surjective _ (Submodule.Quotient.mk_surjective (p := LinearMap.range S.moduleCatToCycles))
    exact Finite.of_injective e e.injective
  letI : Finite (normHomCompSub A g).homology :=
    aux (normHomCompSub A g) (inferInstanceAs (Finite A.V))
  have hp : Nat.card (normHomCompSub A g).homology ≠ 0 := Nat.card_pos.ne'
  simp [herbrandQuotient, card_homology_eq A g hg, hp, div_self]

end Rep.FiniteCyclicGroup
