/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Frobenius
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public noncomputable section
universe u
namespace LocalField
open scoped ValuativeRel
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [hF : IsNonarchimedeanLocalField F]

def IsFiniteArithmeticReciprocity (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] (a : Fˣ) (σ : Gal(E/F)) : Prop :=
  ∃ (M : IntermediateField F (AlgebraicClosure F)) (hM : FiniteDimensional F M)
    (vM : ValuativeRel M) (tM : TopologicalSpace M)
    (hMlocal : @IsNonarchimedeanLocalField M _ vM tM)
    (vL : ValuativeRel (E ⊔ M : IntermediateField F (AlgebraicClosure F)))
    (tL : TopologicalSpace (E ⊔ M : IntermediateField F (AlgebraicClosure F)))
    (_ : @IsNonarchimedeanLocalField (E ⊔ M : IntermediateField F (AlgebraicClosure F)) _ vL tL),
    letI := hM
    letI := vM
    letI := tM
    letI := hMlocal
    letI := vL
    letI := tL
    let L : IntermediateField F (AlgebraicClosure F) := E ⊔ M
    let iM : M →ₐ[F] L := IntermediateField.inclusion le_sup_right
    let iE : E →ₐ[F] L := IntermediateField.inclusion le_sup_left
    letI : Algebra M L := iM.toRingHom.toAlgebra
    ∃ (π : Mˣ) (φ : Gal(L/M)),
      Continuous (algebraMap F M) ∧ Continuous iM ∧
      (∀ x y : F, algebraMap F M x ≤ᵥ algebraMap F M y ↔ x ≤ᵥ y) ∧
      (∀ x y : M, iM x ≤ᵥ iM y ↔ x ≤ᵥ y) ∧
      LocalField.valuation M π = 1 ∧ LocalField.IsFrobenius M L φ ∧
      a / _root_.Units.map (Algebra.norm F) π ∈ Algebra.normGroup F E ∧
      ∀ x : E, iE (σ x) = φ (iE x)

end LocalField
