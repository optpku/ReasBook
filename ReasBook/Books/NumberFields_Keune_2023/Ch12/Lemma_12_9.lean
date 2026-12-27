/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Example_12_68_Norm
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.NatInt

/-! # Lemma 12.4 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped MonoidAlgebra Pointwise

universe u

namespace MonoidAlgebra

variable {G : Type u} [Group G] [Fintype G]

theorem normElement_mul_of_le (H₁ H₂ : Subgroup G) (h : H₁ ≤ H₂) :
    normElement H₁ * normElement H₂ = (Nat.card H₁ : ℤ[G]) • normElement H₂ := by
  classical
  unfold normElement
  rw [Finset.sum_mul]
  calc
    ∑ x : H₁, of ℤ G (x : G) * ∑ y : H₂, of ℤ G (y : G) =
        ∑ _ : H₁, ∑ y : H₂, of ℤ G (y : G) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      let z : H₂ := ⟨x.1, h x.2⟩
      exact Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun y ↦
        (MonoidAlgebra.of ℤ G).map_mul x.1 y.1 |>.symm
    _ = _ := by
      simp [Nat.card_eq_fintype_card]

theorem normElement_mul_self (H : Subgroup G) :
    normElement H * normElement H = (Nat.card H : ℤ[G]) • normElement H :=
  normElement_mul_of_le H H le_rfl

theorem normElement_mul_of_mul_eq_sup (H₁ H₂ : Subgroup G)
    (h : (H₁ : Set G) * (H₂ : Set G) = (H₁ ⊔ H₂ : Set G)) :
    normElement H₁ * normElement H₂ =
      (Nat.card (H₁ ⊓ H₂ : Subgroup G) : ℤ[G]) • normElement (H₁ ⊔ H₂) := by
  classical
  let S := H₁ ⊔ H₂
  let I := H₁ ⊓ H₂
  have l₁ : H₁ ≤ S := le_sup_left
  have l₂ : H₂ ≤ S := le_sup_right
  have hprod : (H₁ : Set G) * (H₂ : Set G) = (S : Set G) := by
    first
    | exact h
    | let T : Set G := (H₁ : Set G) ⊔ (H₂ : Set G)
      have hT : (H₁ : Set G) * (H₂ : Set G) = T := h
      have hm {a b : G} (ha : a ∈ H₁) (hb : b ∈ H₂) : a * b ∈ T := by
        rw [← hT]
        exact Set.mem_mul.mpr ⟨a, ha, b, hb, rfl⟩
      have hi {a : G} (ha : a ∈ T) : a⁻¹ ∈ T := by
        change a ∈ H₁ ∨ a ∈ H₂ at ha
        change a⁻¹ ∈ H₁ ∨ a⁻¹ ∈ H₂
        exact ha.elim (fun ha => Or.inl (H₁.inv_mem ha)) (fun ha => Or.inr (H₂.inv_mem ha))
      let U : Subgroup G := {
        carrier := T
        one_mem' := Or.inl H₁.one_mem
        inv_mem' := hi
        mul_mem' := by
          intro a b ha hb
          change a ∈ H₁ ∨ a ∈ H₂ at ha
          change b ∈ H₁ ∨ b ∈ H₂ at hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact Or.inl (H₁.mul_mem ha hb)
          · exact hm ha hb
          · have hh := hi (hm (H₁.inv_mem hb) (H₂.inv_mem ha))
            simpa [mul_inv_rev] using hh
          · exact Or.inr (H₂.mul_mem ha hb) }
      have hSU : S ≤ U := sup_le (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
        exact S.mul_mem (l₁ ha) (l₂ hb)
      · intro hx
        rw [hT]
        exact hSU hx
  have fac (z : S) : ∃ p : H₁ × H₂, (p.1 : G) * (p.2 : G) = (z : G) := by
    have hz : (z : G) ∈ (S : Set G) := z.property
    rw [← hprod] at hz
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hz
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  let p (z : S) : H₁ × H₂ := Classical.choose (fac z)
  have hp (z : S) : ((p z).1 : G) * ((p z).2 : G) = (z : G) :=
    Classical.choose_spec (fac z)
  let f (q : S × I) : H₁ × H₂ :=
    (⟨((p q.1).1 : G) * (q.2 : G), H₁.mul_mem (p q.1).1.property q.2.property.1⟩,
     ⟨(q.2 : G)⁻¹ * ((p q.1).2 : G), H₂.mul_mem (H₂.inv_mem q.2.property.2) (p q.1).2.property⟩)
  have mid (a b c : G) : (a * b) * (b⁻¹ * c) = a * c := by
    rw [mul_assoc a b, ← mul_assoc b b⁻¹ c]
    simp
  have hf (q : S × I) : ((f q).1 : G) * ((f q).2 : G) = (q.1 : G) :=
    (mid _ _ _).trans (hp q.1)
  have hbij : Function.Bijective f := by
    constructor
    · intro q r hqr
      have hz : q.1 = r.1 := Subtype.ext ((hf q).symm.trans
        ((congrArg (fun x : H₁ × H₂ => (x.1 : G) * (x.2 : G)) hqr).trans (hf r)))
      obtain ⟨z, c⟩ := q
      obtain ⟨w, d⟩ := r
      change z = w at hz
      subst w
      have hc := congrArg (fun x : H₁ × H₂ => (x.1 : G)) hqr
      change ((p z).1 : G) * (c : G) = ((p z).1 : G) * (d : G) at hc
      have hcd : c = d := Subtype.ext (mul_left_cancel hc)
      subst d
      rfl
    · rintro ⟨a, b⟩
      let z : S := ⟨(a : G) * (b : G), S.mul_mem (l₁ a.property) (l₂ b.property)⟩
      let A : G := (p z).1
      let B : G := (p z).2
      have hab : A * B = (a : G) * (b : G) := hp z
      have hc : A⁻¹ * (a : G) = B * (b : G)⁻¹ := by
        calc
          _ = (A⁻¹ * ((a : G) * (b : G))) * (b : G)⁻¹ := by
            rw [← mul_assoc A⁻¹ (a : G) (b : G), mul_assoc (A⁻¹ * (a : G))]
            simp
          _ = _ := by
            rw [← hab, ← mul_assoc A⁻¹ A B]
            simp
      let c : I := ⟨A⁻¹ * (a : G),
        ⟨H₁.mul_mem (H₁.inv_mem (p z).1.property) a.property,
         by
           change A⁻¹ * (a : G) ∈ H₂
           rw [hc]
           exact H₂.mul_mem (p z).2.property (H₂.inv_mem b.property)⟩⟩
      have ha : ((f (z, c)).1 : G) = (a : G) := by
        change A * (A⁻¹ * (a : G)) = (a : G)
        rw [← mul_assoc]
        simp
      have hh := hf (z, c)
      change ((f (z, c)).1 : G) * ((f (z, c)).2 : G) = (a : G) * (b : G) at hh
      rw [ha] at hh
      exact ⟨(z, c), Prod.ext (Subtype.ext ha) (Subtype.ext (mul_left_cancel hh))⟩
  let e : S × I ≃ H₁ × H₂ := Equiv.ofBijective f hbij
  letI : Fintype H₁ := Fintype.ofFinite H₁
  letI : Fintype H₂ := Fintype.ofFinite H₂
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype I := Fintype.ofFinite I
  have hn (H : Subgroup G) [Fintype H] :
      normElement H = Finset.univ.sum (fun x : H => of ℤ G (x : G)) := by
    unfold normElement
    first
    | rfl
    | refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp
  rw [hn H₁, hn H₂, hn S]
  change (Finset.univ.sum (fun a : H₁ => of ℤ G (a : G))) *
    (Finset.univ.sum (fun b : H₂ => of ℤ G (b : G))) =
    (Nat.card I : MonoidAlgebra ℤ G) • Finset.univ.sum (fun z : S => of ℤ G (z : G))
  calc
    _ = Finset.univ.sum (fun a : H₁ => Finset.univ.sum (fun b : H₂ => of ℤ G ((a : G) * (b : G)))) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, map_mul]
    _ = Finset.univ.sum (fun x : H₁ × H₂ => of ℤ G ((x.1 : G) * (x.2 : G))) := by
      rw [Fintype.sum_prod_type]
    _ = Finset.univ.sum (fun q : S × I => of ℤ G (((e q).1 : G) * ((e q).2 : G))) := by
      symm
      exact Equiv.sum_comp e (fun x : H₁ × H₂ => of ℤ G ((x.1 : G) * (x.2 : G)))
    _ = Finset.univ.sum (fun q : S × I => of ℤ G (q.1 : G)) := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      exact congrArg (fun g : G => of ℤ G g) (hf q)
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
      simp only [nsmul_eq_mul, smul_eq_mul, Finset.mul_sum]

theorem normElement_mul_self_of_le (H : Subgroup G) :
    normElement H * normElement H = (Nat.card H : ℤ[G]) • normElement H :=
  normElement_mul_of_le H H le_rfl

end MonoidAlgebra
