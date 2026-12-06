/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Trace

public section

open Module (finrank)

universe u

-- binder context matching mathlib's `FiniteField.algebraMap_norm_eq_prod_pow`
variable (K L : Type u) [Field K] [Field L] [Finite L] [Algebra K L] (x : L)

/- Remark 19.4.6 (1): the norm `N_{E/F}(α)` is the product of the Frobenius
conjugates `σ ^ i (α) = α ^ (#F ^ i)` for `i < [E : F]`. -/
#check (FiniteField.algebraMap_norm_eq_prod_pow (K := K) (L := L) (x := x) :
  algebraMap K L (Algebra.norm K x) = ∏ i ∈ Finset.range (Module.finrank K L), x ^ Nat.card K ^ i)

/- Remark 19.4.6 (2): the trace `Tr_{E/F}(α)` is the sum of the Frobenius
conjugates `σ ^ i (α) = α ^ (#F ^ i)` for `i < [E : F]`. -/
#check (FiniteField.algebraMap_trace_eq_sum_pow (K := K) (L := L) (x := x) :
  algebraMap K L (Algebra.trace K L x) = ∑ i ∈ Finset.range (Module.finrank K L), x ^ Nat.card K ^ i)

end
