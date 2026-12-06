/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_8_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Proposition_16_8_2
@[expose] public section
open Polynomial
open scoped BigOperators
namespace ANTLocal.Ch16
noncomputable def crtFormula {F : Type*} [Field F] {k : ℕ}
    (f g : Fin k → F[X]) : F[X] := by
  classical
  exact ∑ i, g i * (∏ j ∈ Finset.univ.erase i, f j) *
    inverseMod (∏ j ∈ Finset.univ.erase i, f j) (f i)
theorem crtFormula_spec {F : Type*} [Field F] {k : ℕ}
    (f g : Fin k → F[X]) (hnz : ∀ i, f i ≠ 0)
    (hcop : Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    ∀ i, f i ∣ crtFormula f g - g i := by
  sorry

/-- The partial product in the CRT formula equals the source's exact quotient. -/
theorem crtFormula_partial_product {F : Type*} [Field F] {k : ℕ}
    (f : Fin k → F[X]) (i : Fin k) (hi : f i ≠ 0) :
    (∏ j ∈ Finset.univ.erase i, f j) = (∏ j, f j) / f i := sorry

theorem crtFormula_all_solutions {F : Type*} [Field F] {k : ℕ}
    (f g : Fin k → F[X]) (hnz : ∀ i, f i ≠ 0)
    (hcop : Pairwise fun i j ↦ IsCoprime (f i) (f j)) (z : F[X]) :
    (∀ i, f i ∣ z - g i) ↔ (∏ i, f i) ∣ z - crtFormula f g := sorry

end ANTLocal.Ch16
