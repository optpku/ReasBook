/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_3_1

/-! PDF page 545. An SFD entry has a monic nonconstant square-free factor
and positive exponent. The factors are pairwise coprime and the product of
the indicated powers is the input. -/
@[expose] public section
open Polynomial ANTLocal.Ch20

namespace EdFComplexity

theorem algorithmSfd_spec {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0 < w)
    (hq : Fintype.card F = p ^ w) {f : F[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    squarefreeDecomposition f (SFD.sourceRun p w f).entries :=
  squarefreeDecomp_correct p w hp hw hq f hf hdeg

theorem exists_squarefreeDecomp {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    ∃ factors : List (F[X] × ℕ), squarefreeDecomposition f factors := by sorry

end EdFComplexity
