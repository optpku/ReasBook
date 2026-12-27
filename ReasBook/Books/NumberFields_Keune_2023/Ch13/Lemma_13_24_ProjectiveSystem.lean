/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_24_Modulus
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K]

abbrev ArithmeticProjectiveSystem (K : Type u) [Field K] : Type (u + 1) := (Modulus K)ᵒᵖ ⥤ Ab.{u}

namespace ArithmeticProjectiveSystem

abbrev component (F : ArithmeticProjectiveSystem K) (𝔪 : Modulus K) : Ab.{u} := F.obj (op 𝔪)

/-- Normal form for `component`: `F(𝔪)` is the value of the functor `F` at the modulus `𝔪`. -/
theorem component_def (F : ArithmeticProjectiveSystem K) (𝔪 : Modulus K) :
    F.component 𝔪 = F.obj (op 𝔪) := rfl

def mapDvd (F : ArithmeticProjectiveSystem K) {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    F.component 𝔫 ⟶ F.component 𝔪 :=
  F.map (homOfLE h).op

/-- Normal form for `mapDvd`: the transition map `f^𝔫_𝔪` is the image under the functor `F` of
the divisibility `𝔪 ∣ 𝔫` regarded as a morphism `𝔪 ⟶ 𝔫` of the preorder category `M(K)`. -/
theorem mapDvd_def (F : ArithmeticProjectiveSystem K) {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    mapDvd F h = F.map (homOfLE h).op := rfl

def IsMultiplicative (F : ArithmeticProjectiveSystem K) : Prop :=
  ∀ ⦃𝔪 𝔫 : Modulus K⦄, Disjoint 𝔪 𝔫 →
    IsIso (biprod.lift (mapDvd F (Modulus.le_mul_right 𝔪 𝔫))
      (mapDvd F (Modulus.le_mul_left 𝔪 𝔫)))

/-- Defining property of `IsMultiplicative`: for all moduli `𝔪, 𝔫` with `gcd(𝔪, 𝔫) = 1` the
comparison map `F(𝔪𝔫) → F(𝔪) ⊕ F(𝔫)` is an isomorphism. -/
theorem isMultiplicative_iff (F : ArithmeticProjectiveSystem K) :
    IsMultiplicative F ↔ ∀ ⦃𝔪 𝔫 : Modulus K⦄, Disjoint 𝔪 𝔫 →
      IsIso (biprod.lift (mapDvd F (Modulus.le_mul_right 𝔪 𝔫))
        (mapDvd F (Modulus.le_mul_left 𝔪 𝔫))) := Iff.rfl

def IsQuasiMultiplicative [NumberField K] (F : ArithmeticProjectiveSystem K) : Prop :=
  ∀ 𝔪 𝔫 : Modulus K,
    BicartesianSq (mapDvd F (le_sup_right : 𝔫 ≤ 𝔪 ⊔ 𝔫))
      (mapDvd F (le_sup_left : 𝔪 ≤ 𝔪 ⊔ 𝔫))
      (mapDvd F (inf_le_right : 𝔪 ⊓ 𝔫 ≤ 𝔫))
      (mapDvd F (inf_le_left : 𝔪 ⊓ 𝔫 ≤ 𝔪))

theorem isQuasiMultiplicative_iff [NumberField K] (F : ArithmeticProjectiveSystem K) :
    IsQuasiMultiplicative F ↔ ∀ 𝔪 𝔫 : Modulus K,
      BicartesianSq (mapDvd F (le_sup_right : 𝔫 ≤ 𝔪 ⊔ 𝔫))
        (mapDvd F (le_sup_left : 𝔪 ≤ 𝔪 ⊔ 𝔫))
        (mapDvd F (inf_le_right : 𝔪 ⊓ 𝔫 ≤ 𝔫))
        (mapDvd F (inf_le_left : 𝔪 ⊓ 𝔫 ≤ 𝔪)) := Iff.rfl

end ArithmeticProjectiveSystem

end NumberField
