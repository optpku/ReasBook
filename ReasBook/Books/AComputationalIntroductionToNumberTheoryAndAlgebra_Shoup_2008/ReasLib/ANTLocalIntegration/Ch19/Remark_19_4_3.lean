/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_2
public import Mathlib.Logic.Function.Iterate

/-!
# Remark 19.4.3: listing conjugates as iterates

The conjugates of `α` can be listed starting from `α` as the forward iterates
`α, σ α, σ^[2] α, …` of the Frobenius map `σ`.
-/

public section

universe u v

open Ch19.Remark_19_4_2

namespace Ch19.Remark_19_4_3

/-- For any self-map `σ`, the conjugacy class of `α` is the range of the sequence
of forward iterates `n ↦ σ^[n] α`. -/
theorem conjugacyClass_eq_range_iterate {E : Type u} (σ : E → E) (α : E) :
    conjugacyClass σ α = Set.range (fun n : ℕ ↦ σ^[n] α) :=
  sorry

/-- The first displayed conjugate is `α` itself: `σ^[0] α = α`. -/
theorem iterate_zero_eq_self {E : Type u} (σ : E → E) (α : E) :
    σ^[0] α = α :=
  sorry

/-- The successive displayed conjugates are obtained by applying `σ` to the preceding
one: `σ^[n + 1] α = σ (σ^[n] α)`. -/
theorem iterate_succ_eq_apply {E : Type u} (σ : E → E) (n : ℕ) (α : E) :
    σ^[n + 1] α = σ (σ^[n] α) :=
  sorry

/-- Remark 19.4.3. For a finite extension `E/F` with Frobenius `σ`, the conjugacy
class of `α` is the set of elements listed as the forward iterates
`α, σ α, σ^[2] α, …`. -/
theorem conjugacyClass_eq_range_frobenius {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] [Fintype F] [Algebra.IsAlgebraic F E] (α : E) :
    conjugacyClass_frobenius (F := F) α =
      Set.range (fun n : ℕ ↦ (⇑(finiteFrobeniusAlgEquiv (F := F) (E := E)))^[n] α) :=
  sorry

end Ch19.Remark_19_4_3
