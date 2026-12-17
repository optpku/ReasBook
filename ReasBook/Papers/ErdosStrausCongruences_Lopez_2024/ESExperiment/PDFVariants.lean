/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements

/-!
Literal well-defined PDF variants kept separately from approved corrected goals.
These are statements only, not axioms and not claimed proved theorems.
-/
namespace ESExperiment.PDFVariants

/-- Original composite extension: individual divisibility, without the later
product-divisibility correction. It must not inherit the corrected proof. -/
def item25 : Prop := ∀ k : Nat,
  TypeB (4*k+1) ↔ IndividualFactorCondition k

/-- Original printed Corollary 4 omits the coprimality condition. The main
item54 retains the previously approved gcd correction and its checked proof. -/
def item54 : Prop := ∀ k : Nat,
  HasTypeII (4*k+1) ↔ ∃ d : Nat, 0<d ∧
    Egyptian2 (((4*d-1:Nat):ℚ)/(k+d))

end ESExperiment.PDFVariants
