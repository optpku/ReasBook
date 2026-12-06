/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.FieldTheory.Finite.Extension

/-!
# Remark 19.2.1: extensions of finite fields of every degree

If `F` is a finite field and `ℓ ≥ 1`, there is an extension field `E` of degree `ℓ`
over `F`. Mathlib's `FiniteField.Extension` supplies the concrete witness; the shared
owner `FiniteField.exists_finiteExtension_of_finrank` records the existence statement and
the labeled entry below checks it.
-/

public section

universe u

/- Remark 19.2.1: for every finite field `F` and every integer `ℓ ≥ 1` there exists an
extension field `E` of degree `ℓ` over `F`, that is, a finite field with an `F`-algebra
structure of dimension `ℓ`. -/
#check (FiniteField.exists_finiteExtension_of_finrank :
  ∀ (F : Type u) [Field F] [Finite F] (ℓ : ℕ), 1 ≤ ℓ →
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E), Module.finrank F E = ℓ)
