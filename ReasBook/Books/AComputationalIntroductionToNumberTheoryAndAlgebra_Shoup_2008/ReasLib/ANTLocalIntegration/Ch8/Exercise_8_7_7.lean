/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceHashNotions

@[expose] public section

namespace AntStatements.Ch8

/-- Every almost-universal family on the book's nonempty sets obeys the
collision lower bound, also when the input set is a singleton. -/
theorem source_almost_universal_parameter_lower {R S T : Type*}
    [Fintype R] [Nonempty R] [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (hash : R → S → T) (ε : ℝ) (hε : 0 ≤ ε) (h : sourceAlmostUniversal hash ε) :
    (1 : ℝ) / Fintype.card T - (1 : ℝ) / Fintype.card S ≤ ε := by sorry

end AntStatements.Ch8
