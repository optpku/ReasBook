/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_5_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_5_6
/-! The full quadratic-sieve assembly and the final sparse-linear-algebra
improvement. A certificate of the actual selected parity relation is emitted
along with the candidate factor, so correctness is tied to source relations.
Density assumptions remain explicitly heuristic. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.QuadraticSieveAlgorithm
open ANTLocal.QuadraticSieve ANTLocal.QuadraticSieveProgram ANTLocal.SmoothRelations
open ANTLocal.IntRAM ANTLocal.RandomIntRAM
theorem dense_algorithm : ∃ code : RandomIntRAM.Program, Implements code := by sorry
theorem sparse_relation_rows (n y : ℕ) (hn : 1<n) (hy : y<n)
    (a : ℕ) (ha : 0<a) (han : a<n) :
    ((primeBase y).filter (fun p => Odd (a.factorization p))).card ≤ bitLength (n:ℤ) := by sorry
theorem sparse_implementation :
    ∃ code : RandomIntRAM.Program, ∃ storeC storeD : ℕ,
      ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ d : ℕ, ∀ n y z : ℕ,
        1<n → 2≤y → y≤z → (∀ p∈primeBase y, Nat.Coprime p n) →
        ExpectedWithin code [(n:ℤ),(y:ℤ),(z:ℤ)] (Output n y z)
          (ENNReal.ofReal (C*((z:ℝ)+Real.rpow ((primeBase y).card:ℝ) (2+ε))*
            (size n y z:ℝ)^d)) storeC storeD := by sorry
theorem conditional_sparse_qs
    (hDensity : RelationDensityHeuristic sparseY (fun n => selectedZ n (sparseY n))) :
    ∃ code : RandomIntRAM.Program, ∃ storeC storeD : ℕ,
      ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n →
        (∀ p∈primeBase (sparseY n), Nat.Coprime p n) →
        ExpectedWithin code [(n:ℤ),(sparseY n:ℤ),(selectedZ n (sparseY n):ℤ)]
          (Output n (sparseY n) (selectedZ n (sparseY n)))
          (ENNReal.ofReal (Real.exp ((1+ε)*subexpScale n))) storeC storeD := by sorry

/-- For a finite sieve range, the two output cases have the precise source
meaning: too few distinct relations or a completed parity dependency.
A completed dependency with a trivial root need not factor the input. -/
theorem output_has_source_cases (n y z : ℕ) (out : List ℤ) (h : Output n y z out) :
    (goodCount n y z < (primeBase y).card+1 ∧ out=[0]) ∨
    (goodCount n y z ≥ (primeBase y).card+1 ∧ certificateOutput n y z out) := by sorry

end ANTLocal.Ch15.QuadraticSieveAlgorithm
