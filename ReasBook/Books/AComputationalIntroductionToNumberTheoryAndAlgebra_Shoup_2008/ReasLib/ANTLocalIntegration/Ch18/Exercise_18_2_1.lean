/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.GroupTheory.OrderOfElement
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
theorem purely_periodic_sequence {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] (s : ℕ → V)
    (hlin : sequenceMinpoly (F := F) s ≠ 0) (hX : ¬ (X : F[X]) ∣ sequenceMinpoly (F := F) s) :
    ∃ u : (AdjoinRoot (sequenceMinpoly (F := F) s))ˣ,
      (u : AdjoinRoot (sequenceMinpoly (F := F) s))=AdjoinRoot.root (sequenceMinpoly (F := F) s) ∧
      0 < orderOf u ∧ (∀ n : ℕ, s (n+orderOf u)=s n) ∧
      ∀ p : ℕ, 0 < p → (∀ n : ℕ, s (n+p)=s n) → orderOf u ∣ p := by sorry
end ANTLocal.Ch18
