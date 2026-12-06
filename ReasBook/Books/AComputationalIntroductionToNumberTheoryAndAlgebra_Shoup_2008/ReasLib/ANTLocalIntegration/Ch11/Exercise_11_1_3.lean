/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_1_3_PrimePowerOrder
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas

@[expose] public section
namespace DiscreteLog

open AntStatements.Ch11

noncomputable def orderOfUnit (n : ℕ) (a : (ZMod n)ˣ) : ℕ :=
  n.primeFactors.lcm (primePowerOrder n a)

theorem orderOfUnit_spec (n : ℕ) (hn : 0 < n) (a : (ZMod n)ˣ) :
    orderOfUnit n a = orderOf a ∧ a ^ orderOfUnit n a = 1 ∧
      orderOfUnit n a ∣ n.totient :=
  sorry

/-- The factorizations of n and of every p−1 are supplied, in the same
order as the distinct prime powers of n. -/
theorem multiplicative_order_from_factorizations :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (n : ℕ) (a : (ZMod n)ˣ), 0 < n →
      ∀ (f : List (ℕ × ℕ)) (g : List (List (ℕ × ℕ))),
        (f.map Prod.fst).Nodup → (∀ t ∈ f, t.1.Prime ∧ 0 < t.2) →
        (f.map (fun t => t.1 ^ t.2)).prod = n → g.length = f.length →
        (∀ i : Fin f.length, sourcePrimeFactorization (f[i.val]).1 (g.getD i.val [])) →
        let input := [(n : ℤ), ((a : ZMod n).val : ℤ), (f.length : ℤ)] ++
          sourceFactorizationEncoding f ++
          g.flatMap (fun fs => (fs.length : ℤ) :: sourceFactorizationEncoding fs)
        ANTLocal.IntRAM.ComputesWithin code input [(orderOf a : ℤ)]
          (K * (n.size + 1)^e) C d :=
  sorry

end DiscreteLog
