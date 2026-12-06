/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_9_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_9_2
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16
theorem minimal_polynomial_branches {F E : Type*} [Field F] [CommRing E]
    [Algebra F E] (a : E) :
    ((minpoly F a).Monic ∨ minpoly F a=0) ∧
    (∀ p : F[X], aeval a p=0 ↔ minpoly F a ∣ p) ∧
    (minpoly F a ≠ 0 →
      Nonempty (AdjoinRoot (minpoly F a) ≃ₐ[F] Algebra.adjoin F {a}) ∧
      ∃ b : Module.Basis (Fin (minpoly F a).natDegree) F (Algebra.adjoin F {a}),
        ∀ i, ((b i : Algebra.adjoin F {a}) : E)=a^i.val) ∧
    (minpoly F a=0 → Function.Injective (aeval a : F[X] →ₐ[F] E) ∧
      Nonempty (Algebra.adjoin F {a} ≃ₐ[F] F[X]) ∧
      ¬ Module.Finite F (Algebra.adjoin F {a})) ∧
    (Subsingleton E → minpoly F a=1) ∧
    (Nontrivial E → minpoly F a ≠ 0 → 0 < (minpoly F a).natDegree) := by sorry
end ANTLocal.Ch16
