/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_8_3
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
open Polynomial
open scoped BigOperators
namespace ANTLocal.Ch16
theorem polynomial_quotient_crt_equiv {F : Type*} [Field F] {k : ℕ}
    (f : Fin k → F[X]) (hnz : ∀ i, f i ≠ 0)
    (hcop : Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    ∃ e : AdjoinRoot (∏ i, f i) ≃ₐ[F] (∀ i, AdjoinRoot (f i)),
      ∀ g : F[X], ∀ i, e (AdjoinRoot.mk _ g) i = AdjoinRoot.mk (f i) g := by
  sorry
end ANTLocal.Ch16
