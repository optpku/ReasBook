/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
@[expose] public section
namespace ANTLocal.Ch16.Distinguished
def RepresentsIrreducibles {D : Type*} [CommRing D] [IsDomain D] (S : Set D) : Prop :=
  (∀ p ∈ S, Irreducible p) ∧ ∀ p : D, Irreducible p → ∃! q, q ∈ S ∧ Associated q p
def Factorization {D : Type*} [CommRing D] (S : Set D) (a : D)
    (u : Dˣ) (factors : List D) : Prop :=
  (∀ p ∈ factors, p ∈ S) ∧ a = (u : D) * factors.prod
theorem associated_equivalence (D : Type*) [CommRing D] [IsDomain D] :
    Equivalence (Associated : D → D → Prop) := by sorry
theorem irreducible_of_associated {D : Type*} [CommRing D] [IsDomain D]
    (p q : D) (hp : Irreducible p) (h : Associated p q) : Irreducible q := by sorry
theorem uniqueFactorization_iff (D : Type*) [CommRing D] [IsDomain D]
    (S : Set D) (hS : RepresentsIrreducibles S) :
    UniqueFactorizationMonoid D ↔
      ∀ a : D, a ≠ 0 → ∃ (u : Dˣ) (factors : List D), Factorization S a u factors ∧
        ∀ (v : Dˣ) (other : List D), Factorization S a v other →
          u = v ∧ factors.Perm other := by sorry
end ANTLocal.Ch16.Distinguished
