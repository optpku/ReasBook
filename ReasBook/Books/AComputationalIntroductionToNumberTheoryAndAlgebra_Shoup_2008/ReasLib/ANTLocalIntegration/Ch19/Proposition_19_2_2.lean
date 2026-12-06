/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.AdjoinRoot

/-! Proposition 19.2.2: finite extensions and irreducible polynomial quotients. -/
@[expose] public section
namespace ANTLocal.Ch19
universe u v

theorem extension_as_irreducible_quotient
    (F : Type u) [Field F] [Finite F] (E : Type v) [Field E]
    [Algebra F E] [FiniteDimensional F E] :
    ∃ f : Polynomial F, f.Monic ∧ Irreducible f ∧
      f.natDegree = Module.finrank F E ∧ Nonempty (E ≃ₐ[F] AdjoinRoot f) := by
  sorry

theorem irreducible_quotient_dimension (F : Type u) [Field F]
    (f : Polynomial F) (hf : Irreducible f) :
    Module.finrank F (AdjoinRoot f) = f.natDegree := by
  sorry

theorem irreducible_quotient_is_field (F : Type u) [Field F]
    (f : Polynomial F) (hf : Irreducible f) :
    IsField (AdjoinRoot f) := by
  sorry

theorem extension_exists_iff_irreducible (F : Type u) [Field F] [Finite F]
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = ℓ) ↔
    ∃ f : Polynomial F, Irreducible f ∧ f.natDegree = ℓ := by
  sorry
end ANTLocal.Ch19
