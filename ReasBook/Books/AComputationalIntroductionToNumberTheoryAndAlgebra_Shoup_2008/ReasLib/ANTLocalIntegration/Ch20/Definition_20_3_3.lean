/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_3_1

/-! PDF page 545, the definition after the list of four conditions. A
square-free decomposition is a list of coprime factors with exponents.
Distinct exponents are an invariant of SFD's output and need not hold in
an arbitrary square-free decomposition. -/
@[expose] public section
open Polynomial

namespace ANTLocal.Ch20

/-- The source's four conditions on a square-free decomposition. -/
def IsSquarefreeDecomposition {F : Type*} [Field F]
    (f : F[X]) (factors : List (F[X] × ℕ)) : Prop :=
  (∀ entry ∈ factors, entry.1.Monic ∧ 0 < entry.1.natDegree ∧ Squarefree entry.1 ∧ 0 < entry.2) ∧
    factors.Pairwise (fun a b ↦ IsCoprime a.1 b.1) ∧
    (factors.map (fun entry ↦ entry.1^entry.2)).prod = f

theorem sfd_spec_implies_squarefree_decomposition {F : Type*} [Field F]
    (f : F[X]) (factors : List (F[X] × ℕ)) (h : squarefreeDecomposition f factors) :
    IsSquarefreeDecomposition f factors := by sorry

theorem sfd_produces_squarefree_decomposition {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0 < w)
    (hq : Fintype.card F = p^w) (f : F[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    IsSquarefreeDecomposition f (SFD.sourceRun p w f).entries :=
  sfd_spec_implies_squarefree_decomposition f (SFD.sourceRun p w f).entries
    (SFD.source_run_correct p w hp hw hq f hf hdeg).2

end ANTLocal.Ch20
