/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_64_Embedding
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-! # Theorem 14.24 · Keune, *Number Fields* -/

open scoped NumberField

@[expose] public section

universe u

theorem exists_intermediateField_isAbelianGalois_cyclotomic (K : Type u) [Field K]
    [NumberField K] [IsAbelianGalois ℚ K] :
    ∃ (m : ℕ) (_ : NeZero m), ∃ E : IntermediateField ℚ (CyclotomicField m ℚ),
      IsAbelianGalois ℚ E ∧ Nonempty (K ≃ₐ[ℚ] E) := by
  obtain ⟨n,hn,⟨f⟩⟩ := NumberField.NFWeber.embedding K
  exact ⟨n,hn,f.fieldRange,IsAbelianGalois.of_algHom f.equivFieldRange.symm.toAlgHom,
    ⟨f.equivFieldRange⟩⟩

theorem exists_algHom_isAbelianGalois_cyclotomic (K : Type u) [Field K]
    [NumberField K] [IsAbelianGalois ℚ K] :
    ∃ (m : ℕ) (_ : NeZero m), ∃ φ : K →ₐ[ℚ] CyclotomicField m ℚ,
      Function.Injective φ := by
  obtain ⟨n,hn,⟨f⟩⟩ := NumberField.NFWeber.embedding K
  exact ⟨n,hn,f,f.injective⟩

end
