/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.QuadraticSieve
/-! Bookkeeping retains prime factors during stripping, at the same time
bound. Output is sparse (prime factors with multiplicity), not a dense z×k
table whose output length could invalidate that bound. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SieveFactorizations
open ANTLocal.QuadraticSieve ANTLocal.SmoothRelations ANTLocal.IntRAM ANTLocal.RandomIntRAM
def encode (n y z : ℕ) (ps : Fin z → List ℕ) : List ℤ := by
  classical
  exact (List.finRange z).flatMap (fun i => if Good n y z (i.val+1) then
    [1,((ps i).length:ℤ)]++(ps i).map Int.ofNat else [0])
theorem factorization_at_same_cost :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ n y z : ℕ, 1<n → 2≤y → y≤z →
        ExpectedWithin code [(n:ℤ),(y:ℤ),(z:ℤ)]
          (fun out => ∃ ps : Fin z → List ℕ, out=encode n y z ps ∧
            ∀ i, Good n y z (i.val+1) →
              (ps i).prod=value n (i.val+1) ∧ (∀ p∈ps i, p.Prime ∧ p≤y))
          (ENNReal.ofReal ((C:ℝ)*z*(1+Real.log (Real.log (y+2)))*
            ((bitLength (n:ℤ)+bitLength (y:ℤ)+bitLength (z:ℤ):ℕ):ℝ)^d))
          storeC storeD := by sorry
end ANTLocal.Ch15.SieveFactorizations
