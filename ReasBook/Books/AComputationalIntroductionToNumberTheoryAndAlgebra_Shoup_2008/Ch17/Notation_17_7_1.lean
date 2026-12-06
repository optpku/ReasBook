/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Example_17_7_1
@[expose] public section

open Polynomial
namespace ANTLocal.Ch17.ReedSolomon

/-- The received coordinates and the exact set of positions where transmission changed a value. -/
structure ReceivedWord {F : Type*} [Field F] {k : ℕ} (x : Fin k → F) (g : F[X]) where
  received : Fin k → F
  corrupted : Finset (Fin k)
  corrupted_spec : ∀ i, i ∈ corrupted ↔ received i ≠ encodeAtNodes x g i

noncomputable def receivedWord {F : Type*} [Field F] {k : ℕ}
    (x z : Fin k → F) (g : F[X]) : ReceivedWord x g := by
  classical
  exact ⟨z, Finset.univ.filter (fun i => z i ≠ encodeAtNodes x g i), by simp⟩

def receivedWithinℓ {F : Type*} [Field F] {k : ℕ}
    (x z : Fin k → F) (g : F[X]) (ℓ : ℕ) : Prop :=
  distance x z g ≤ ℓ

theorem ReceivedWord.corrupted_card_eq_distance {F : Type*} [Field F] {k : ℕ}
    {x : Fin k → F} {g : F[X]} (D : ReceivedWord x g) :
    D.corrupted.card = distance x D.received g := by sorry

theorem ReceivedWord.receivedWithinℓ_of_corrupted_card {F : Type*} [Field F] {k : ℕ}
    {x : Fin k → F} {g : F[X]} (D : ReceivedWord x g) {ℓ : ℕ}
    (h : D.corrupted.card ≤ ℓ) : receivedWithinℓ x D.received g ℓ := by
  simpa only [receivedWithinℓ, D.corrupted_card_eq_distance] using h

end ANTLocal.Ch17.ReedSolomon
