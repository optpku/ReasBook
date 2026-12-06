/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_7
public import Mathlib.Data.ZMod.Units
/-! Concrete quotient realization. Source correction: a factor of degree
s alone need not have a primitive r-th root (e.g. r=6,p=5 has a degree-two
factor whose roots have order 3). Choose the minimal polynomial of a
primitive r-th root, as constructed immediately before the example. This
retains the original map and the required order r without the false claim
that every degree-s irreducible factor works. References stay unchanged. -/
@[expose] public section
namespace ANTLocal.Ch21
open Polynomial
theorem primitive_factor_realization (p r : ℕ) [Fact p.Prime] (hr : 0<r)
    (hpr : Nat.Coprime p r) :
    ∃ f : (ZMod p)[X], ∃ hi : Irreducible f,
      f.Monic ∧ f∣modulus p r ∧
      f.natDegree=orderOf (ZMod.unitOfCoprime p hpr) ∧
      letI : Fact (Irreducible f) := ⟨hi⟩
      IsPrimitiveRoot (AdjoinRoot.root f) r ∧
        ∃ hζ : (AdjoinRoot.root f)^r=1,
          ∀ g : (ZMod p)[X],
            τ p r (AdjoinRoot f) (AdjoinRoot.root f) hζ (AdjoinRoot.mk (modulus p r) g)=
              AdjoinRoot.mk f g := by sorry
end ANTLocal.Ch21
