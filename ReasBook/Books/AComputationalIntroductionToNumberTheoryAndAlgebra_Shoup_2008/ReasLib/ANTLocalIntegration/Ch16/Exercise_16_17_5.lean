/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_2
@[expose] public section
namespace ANTLocal.Ch16.Exercise_16_17_5
theorem associated_equivalence (D : Type*) [CommRing D] [IsDomain D] :
    Equivalence (Associated : D → D → Prop) := by sorry
theorem irreducible_of_associated {D : Type*} [CommRing D] [IsDomain D]
    (p q : D) (hp : Irreducible p) (h : Associated p q) : Irreducible q := by sorry
theorem uniqueFactorization_iff (D : Type*) [CommRing D] [IsDomain D]
    (S : Set D) (hS : Distinguished.RepresentsIrreducibles S) :
    UniqueFactorizationMonoid D ↔
      ∀ a : D, a ≠ 0 → ∃ (u : Dˣ) (factors : List D), Distinguished.Factorization S a u factors ∧
        ∀ (v : Dˣ) (other : List D), Distinguished.Factorization S a v other →
          u = v ∧ factors.Perm other := by sorry
end ANTLocal.Ch16.Exercise_16_17_5
