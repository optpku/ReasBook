/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
@[expose] public section
namespace ANTLocal.Ch18
def recurrenceStep {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {k : ℕ} (c : Fin (k+1) → F) (window : Fin (k+1) → V) : Fin (k+1) → V :=
  fun i ↦ if h : i.val+1 < k+1 then window ⟨i.val+1,h⟩ else ∑ j, c j • window j
def recurrenceWindow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {k : ℕ} (c : Fin (k+1) → F) (initial : Fin (k+1) → V) : ℕ → Fin (k+1) → V
  | 0 => initial
  | n+1 => recurrenceStep c (recurrenceWindow c initial n)
def recurrenceSequence {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {k : ℕ} (c : Fin (k+1) → F) (initial : Fin (k+1) → V) : ℕ → V :=
  fun n ↦ recurrenceWindow c initial n 0
theorem recurrence_enumeration {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {k : ℕ} (c : Fin (k+1) → F) (initial : Fin (k+1) → V) :
    (∀ i : Fin (k+1), recurrenceSequence c initial i.val=initial i) ∧
    (∀ n : ℕ, recurrenceSequence c initial (n+k+1)=
      ∑ j : Fin (k+1), c j • recurrenceSequence c initial (n+j.val)) ∧
    ∀ (n : ℕ) (i : Fin (k+1)),
      recurrenceWindow c initial n i=recurrenceSequence c initial (n+i.val) := by sorry
end ANTLocal.Ch18
