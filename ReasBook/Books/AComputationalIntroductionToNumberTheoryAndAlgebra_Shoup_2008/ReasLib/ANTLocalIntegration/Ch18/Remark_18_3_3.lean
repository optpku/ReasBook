/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_3_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1

@[expose] public section
open Polynomial

namespace ANTLocal.Ch18

/-- MP's actual stop test needs only the first pairing, using the full-rank
condition and the invariant that g is a monic divisor of phi. -/
theorem monic_divisor_eq_minpoly_of_first_pairing_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (s : ℕ → V) (g : F[X])
    (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (hMonic : g.Monic) (hDiv : g ∣ sequenceMinpoly (F := F) s)
    (hstop : GeneratingPolynomial.star g s = 0) :
    g = sequenceMinpoly (F := F) s :=
  sorry

end ANTLocal.Ch18
