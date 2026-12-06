/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_4_1_Problems
/-! Factoring and computing Euler φ are polynomial-time equivalent, using
actual finite oracle-reduction programs. The old problem owners are retained
for public API compatibility; their free cost structures are not used as
evidence for the computational claims below. Oracle INTERNAL computation is
excluded from reduction overhead, while request/response bits are charged. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch10.TotientReduction
open ANTLocal.ExponentFactoring ANTLocal.IntRAM ANTLocal.RandomIntRAM
def TotientOracle (O : Oracles) : Prop :=
  ∀ n : ℕ, 0<n → O 0 (serialize [(n:ℤ)])=serialize [(n.totient:ℤ)]
def FactoringOracle (O : Oracles) : Prop :=
  ∀ n : ℕ, 0<n → ∃ ps : List ℕ, (∀ p∈ps, p.Prime) ∧ ps.prod=n ∧
    O 0 (serialize [(n:ℤ)])=serialize (ps.map Int.ofNat)
def FactoringFromTotient : Prop :=
  ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
    ∀ O, TotientOracle O → ∀ n : ℕ, 0<n →
      ExpectedOracleWithin code O [(n:ℤ)] (FactorList n)
        (C*(bitLength (n:ℤ):ℝ≥0∞)^d) storeC storeD
def TotientFromFactoring : Prop :=
  ∃ code : RandomIntRAM.Program,
    (∀ dest, RandomIntRAM.Instr.bit dest∉code) ∧
    ∃ C d storeC storeD : ℕ, 0<C ∧ ∀ O, FactoringOracle O → ∀ n : ℕ, 0<n →
      ExpectedOracleWithin code O [(n:ℤ)] (fun out => out=[(n.totient:ℤ)])
        (C*(bitLength (n:ℤ):ℝ≥0∞)^d) storeC storeD
end ANTLocal.Ch10.TotientReduction

namespace Ch10
theorem totient_eq_product_factorization {n : ℕ} (hn : n≠0) :
    n.totient=∏ p∈n.factorization.support, p^(n.factorization p-1)*(p-1) :=
  Nat.totient_eq_prod_factorization hn
theorem factorizationReducibleToTotient : ANTLocal.Ch10.TotientReduction.FactoringFromTotient := by sorry
theorem totientReducibleToFactorization : ANTLocal.Ch10.TotientReduction.TotientFromFactoring := by sorry
theorem factorization_totient_equivalent :
    ANTLocal.Ch10.TotientReduction.FactoringFromTotient ∧
      ANTLocal.Ch10.TotientReduction.TotientFromFactoring := by sorry
end Ch10
