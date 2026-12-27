/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Reduction

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open CategoryTheory LinearMap Rep.FiniteCyclicGroup

set_option maxHeartbeats 1200000 in
lemma period {R : Type} [CommRing R] {G : Type} [CommGroup G] [Fintype G] (A : Rep.{u} R G) (g : G)
    {Q : Type*} [AddCommGroup Q] [Module R Q] [Finite Q] (π : A →ₗ[R] Q) (hs : Function.Surjective π)
    (hd : ∀ x, π x = 0 → π (A.ρ g x - x) = 0)
    (hn : ∀ x, π x = 0 → π (A.norm.hom x) = 0)
    (e₁ : ∀ x, π x = 0 → A.norm.hom x = 0 → ∃ b, π b = 0 ∧ A.ρ g b - b = x)
    (e₀ : ∀ x, π x = 0 → A.ρ g x - x = 0 → ∃ b, π b = 0 ∧ A.norm.hom b = x) :
    herbrandQuotient A g = 1 := by
  let S := subCompNormHomUniform A g
  let T := normHomCompSubUniform A g
  have h₁ := card_complex (R := R) S (Q := Q) (Q' := Q) π hs π hn (fun x hx h => (e₁ x hx h).imp fun _ a => a.2)
    (fun x hx => e₀ (S.g x) hx (T.moduleCat_zero_apply x))
  have h₀ := card_complex (R := R) T (Q := Q) (Q' := Q) π hs π hd (fun x hx h => (e₀ x hx h).imp fun _ a => a.2)
    (fun x hx => e₁ (T.g x) hx (S.moduleCat_zero_apply x))
  change Nat.card T.homology * (Nat.card (range (π.comp S.g.hom)) *
    Nat.card (range (π.comp S.f.hom))) = Nat.card Q at h₀
  rw [mul_comm (Nat.card (range (π.comp S.g.hom)))] at h₀
  have hp : Nat.card T.homology ≠ 0 := by
    intro h; rw [h,zero_mul] at h₀; exact Nat.card_pos.ne' h₀.symm
  have he := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos Nat.card_pos Nat.card_pos) (h₁.trans h₀.symm)
  change (Nat.card S.homology : ℚ) / Nat.card T.homology = 1
  rw [he,div_self (by exact_mod_cast hp)]

end NFLocal
