/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_32_Herbrand
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open LinearMap
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1200000 in
lemma factor {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : A →ₗ[R] C) (h : ker f ≤ ker g) :
    Nat.card (range f) = Nat.card (range (f.comp (ker g).subtype)) * Nat.card (range g) := by
  let φ := ((ker f).liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap
  have he (x : A) : φ (f.rangeRestrict x) = g x := by
    change φ (f.quotKerEquivRange (Submodule.Quotient.mk x)) = _
    simp [φ]
  have hr : range φ = range g := by
    ext y
    constructor
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩; exact ⟨x,(he x).symm⟩
    · rintro ⟨x,rfl⟩; exact ⟨_,he x⟩
  have hk : range ((range f).subtype.comp (ker φ).subtype) = range (f.comp (ker g).subtype) := by
    ext b
    constructor
    · rintro ⟨⟨⟨_,x,rfl⟩,hx⟩,rfl⟩
      exact ⟨⟨x,(he x).symm.trans (mem_ker.mp hx)⟩,rfl⟩
    · rintro ⟨⟨x,hx⟩,rfl⟩
      exact ⟨⟨f.rangeRestrict x,(he x).trans hx⟩,rfl⟩
  have hc : Nat.card (ker φ) * Nat.card (range f ⧸ ker φ) = Nat.card (range f) :=
    (ker φ).toAddSubgroup.card_mul_index
  rw [Nat.card_congr φ.quotKerEquivRange.toEquiv,hr,
    Nat.card_congr (LinearEquiv.ofInjective ((range f).subtype.comp (ker φ).subtype)
      ((range f).subtype_injective.comp (ker φ).subtype_injective)).toEquiv,hk] at hc
  exact hc.symm

lemma card_surj {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B] (f : A →ₗ[R] B)
    (h : Function.Surjective f) : Nat.card (range f) = Nat.card B :=
  Nat.card_congr (Equiv.ofBijective (range f).subtype
    ⟨(range f).subtype_injective,fun y => ⟨⟨y,h y⟩,rfl⟩⟩)

end NFLocal
