/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_2_Conjugates
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Remark 19.4.2: conjugates over a finite field

Let `F` be a finite field, `E/F` an extension and `σ` the Frobenius map of `E` over
`F`. The conjugate-to relation `β = σ^i α` (`i : ℤ`) is an equivalence relation, and
its classes are the conjugacy classes.
-/

public section

universe u v

open Ch19.Remark_19_4_2

namespace Ch19.Remark_19_4_2

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- The q-power Frobenius is the canonical automorphism over a finite field,
including q=p^w with w>1 (PDF p. 534). -/
noncomputable def finiteFrobeniusAlgEquiv [Fintype F] [Algebra.IsAlgebraic F E] :
    E ≃ₐ[F] E :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F E

/-- The source-facing Frobenius is Mathlib's Frobenius automorphism. -/
theorem finiteFrobeniusAlgEquiv_eq [Fintype F] [Algebra.IsAlgebraic F E] :
    finiteFrobeniusAlgEquiv (F := F) (E := E) = FiniteField.frobeniusAlgEquivOfAlgebraic F E := by
  rw [finiteFrobeniusAlgEquiv]

theorem finiteFrobenius_periodic [Fintype F] [Algebra.IsAlgebraic F E] [Finite E] (a : E) :
    ∃ n : ℕ, 0 < n ∧ (⇑(finiteFrobeniusAlgEquiv (F := F) (E := E)))^[n] a = a := sorry

theorem isConjugate_iff_exists_frobenius_iterate
    [Fintype F] [Algebra.IsAlgebraic F E] [Finite E] (α β : E) :
    IsConjugate (⇑(FiniteField.frobeniusAlgHom F E)) β α ↔
      ∃ i : ℤ, β = (finiteFrobeniusAlgEquiv (F := F) (E := E) ^ i) α := sorry

theorem coe_frobeniusAlgEquiv_finite [Fintype F] [Algebra.IsAlgebraic F E] :
    ⇑(finiteFrobeniusAlgEquiv (F := F) (E := E)) =
      ⇑(FiniteField.frobeniusAlgHom F E) := sorry

theorem frobeniusAlgEquiv_zpow_apply [Fintype F] [Algebra.IsAlgebraic F E] (i : ℤ) (α : E) :
    (finiteFrobeniusAlgEquiv (F := F) (E := E) ^ i) α =
      if 0 ≤ i then (⇑(FiniteField.frobeniusAlgHom F E))^[i.toNat] α
      else (⇑((finiteFrobeniusAlgEquiv (F := F) (E := E))⁻¹))^[(-i).toNat] α := sorry

noncomputable def conjugacySetoid_frobenius [Fintype F] [Algebra.IsAlgebraic F E] [Finite E] :
    Setoid E :=
  conjugacySetoid (⇑(finiteFrobeniusAlgEquiv (F := F) (E := E)))
    (finiteFrobenius_periodic (F := F))

noncomputable def conjugacyClass_frobenius [Fintype F] [Algebra.IsAlgebraic F E] (α : E) :
    Set E :=
  conjugacyClass (⇑(finiteFrobeniusAlgEquiv (F := F) (E := E))) α

end Ch19.Remark_19_4_2
