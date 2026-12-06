/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Proposition_16_15_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_8_3_Foundation

@[expose] public section

open Polynomial

namespace ReversedLaurent

/-- The source embeds F(X) using X=T⁻¹ in the underlying Laurent series in T.
Periodicity is imposed on the tail at increasing powers of T. -/
theorem exercise_17_8_3 {F : Type*} [Field F]
    (z : ANTLocal.Ch16.Reversed.Series F)
    (hz : UltimatelyPeriodic (fun i : ℕ => ANTLocal.Ch16.Reversed.coeff z (-(i:ℤ)))) :
    ∃ (e : RatFunc F →ₐ[F] ANTLocal.Ch16.Reversed.Series F) (f : RatFunc F),
      Function.Injective e ∧
      (∀ p : F[X], e (algebraMap F[X] (RatFunc F) p) =
        ANTLocal.Ch16.Reversed.polynomialMap F p) ∧ e f=z := by sorry

end ReversedLaurent
