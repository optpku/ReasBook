/-
Authors: Yankun Wang
-/

module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Even
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Proposition_12_2_1_JacobiHom

/-! Exercise 12.2.3. Squares have index 2^r in the unit group, whereas the
nontrivial Jacobi kernel has index 2. Hence the relative index is 2^(r-1).
No additional containment in the reverse direction or trivial-kernel hypothesis
is imposed. The original exercise is consistent, including for n=15. -/
@[expose] public section
open NumberTheorySymbols
namespace jacobiSym

theorem squareUnits_le_jacobiKernel (n : ℕ) [NeZero n] (hn : Odd n) :
    Subgroup.square (ZMod n)ˣ ≤ (jacobiUnits n).ker := by
  sorry

theorem jacobiKernel_eq_top_of_isSquare (n : ℕ) [NeZero n] (hn : Odd n)
    (hs : IsSquare n) : (jacobiUnits n).ker = ⊤ := by
  sorry

theorem jacobiKernel_index_eq_two_of_not_isSquare (n : ℕ) [NeZero n] (hn : Odd n)
    (hs : ¬ IsSquare n) : (jacobiUnits n).ker.index = 2 := by
  sorry

theorem jacobiKernel_relIndex_squareUnits_of_not_isSquare
    (n : ℕ) [NeZero n] (hn : Odd n) (hs : ¬ IsSquare n) :
    (Subgroup.square (ZMod n)ˣ).relIndex (jacobiUnits n).ker =
      2 ^ (n.primeFactors.card - 1) := by
  sorry
end jacobiSym
