/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.ZMod.Units
/-! Solovay–Strassen: the Jacobi-congruence subgroup, prime/composite cases,
and a one-sided probabilistic test with actual binary-RAM expected time. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.SolovayStrassen
def Good (n : ℕ) (a : (ZMod n)ˣ) : Prop :=
  (a.val : ZMod n)^((n-1)/2) = (jacobiSym (a.val.val : ℤ) n : ZMod n)
theorem good_subgroup (n : ℕ) (hn : Odd n) (hn₁ : 1 < n) :
    ∃ G : Subgroup (ZMod n)ˣ, ∀ a, a ∈ G ↔ Good n a := by sorry
theorem prime_case (n : ℕ) (hn : Odd n) (hp : n.Prime) :
    ∀ a : (ZMod n)ˣ, Good n a := by sorry
theorem composite_case (n : ℕ) (hn : Odd n) (hn₁ : 1 < n) (hc : ¬ n.Prime) :
    {a : (ZMod n)ˣ | Good n a} ⊂ Set.univ := by sorry

/-- A sampled nonzero residue is accepted precisely when it represents a member of Gₙ. -/
def Accepts (n : ℕ) (a : ℕ) : Prop :=
  a.Coprime n ∧ (a : ZMod n) ^ ((n - 1) / 2) = (jacobiSym (a : ℤ) n : ZMod n)

theorem accepts_iff_good (n a : ℕ) (hn : 1 < n) (ha : a < n) :
    Accepts n a ↔ ∃ u : (ZMod n)ˣ, (u : ZMod n) = (a : ZMod n) ∧ Good n u := by sorry

/-- Counting the accepting representatives of a uniform sample in {1,...,n-1}. -/
theorem composite_acceptance_count (n : ℕ) (hn : Odd n) (hn₁ : 1 < n) (hc : ¬ n.Prime) :
    letI := Classical.propDecidable
    2 * ((Finset.Ico 1 n).filter (Accepts n)).card ≤ n - 1 := by sorry

open ANTLocal.IntRAM ANTLocal.RandomIntRAM
theorem primality_test :
    ∃ code : RandomIntRAM.Program, ∃ C storeC storeD : ℕ, 0 < C ∧
      ∀ n : ℕ, Odd n → 1 < n →
        ExpectedWithin code [(n:ℤ)] (fun out => out = [0] ∨ out = [1])
          (C * (bitLength (n:ℤ) : ℝ≥0∞)^3) storeC storeD ∧
        (n.Prime → outcomeProbability code noOracles [(n:ℤ)] (fun out => out=[1]) = 1) ∧
        (¬ n.Prime → outcomeProbability code noOracles [(n:ℤ)] (fun out => out=[1]) ≤ 1/2) := by
  sorry
end ANTLocal.Ch12.SolovayStrassen
