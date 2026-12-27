/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_79_Values
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.RingTheory.Ideal.Pointwise

/-! # Theorem 9.40 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField Pointwise
open IsCyclotomicExtension.Rat

namespace NumberField

theorem inertia_and_decomposition_fields_characterValues
    (N : ℕ) [NeZero N] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] [IsAbelianGalois ℚ L]
    (K : IntermediateField ℚ L) [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))] :
    let T := P.inertia Gal(K/ℚ)
    let Z := MulAction.stabilizer Gal(K/ℚ) P
    let r := AlgEquiv.restrictNormalHom K
    let X := intermediateFieldEquivSubgroupChar N L ℂ K
    let D := intermediateFieldEquivSubgroupChar N L ℂ
    ∀ χ : DirichletCharacter ℂ N,
      (χ ∈ D (IntermediateField.fixedField (T.comap r)) ↔
        χ ∈ X ∧ χ.primitiveCharacter (p : ZMod χ.conductor) ≠ 0) ∧
      (χ ∈ D (IntermediateField.fixedField (Z.comap r)) ↔
        χ ∈ X ∧ χ.primitiveCharacter (p : ZMod χ.conductor) = 1) := by
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  letI : Q.IsMaximal := hQ
  letI : Q.LiesOver P := hQP
  letI : Q.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.trans Q P _
  dsimp only
  intro χ
  rw [Q.over_def P, ← NFChars.restrict_I Q K, ← NFChars.restrict_Z Q K,
    NFChars.pullback_char, NFChars.pullback_char, NFChars.inertia_values N L p Q,
    NFChars.decomposition_values N L p Q]
  exact ⟨Iff.rfl,Iff.rfl⟩

end NumberField
