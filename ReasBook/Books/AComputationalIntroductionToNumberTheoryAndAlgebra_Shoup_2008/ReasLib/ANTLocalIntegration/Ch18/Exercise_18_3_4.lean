/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_3_4
@[expose] public section
open Polynomial
open scoped ENNReal
namespace ANTLocal.Ch18
theorem one_projection_success_probability {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (phi : F[X]) (hphi : phi.Monic) (r : ℕ) (f : Fin r → F[X]) (e : Fin r → ℕ)
    (hf : ∀ i, (f i).Monic ∧ Irreducible (f i) ∧ 0 < e i)
    (hd : Function.Injective f) (hfactor : phi=∏ i, f i^e i) :
    lambdaPhi phi 1=∏ i, (1-1/(Fintype.card F:ℚ)^(f i).natDegree) ∧
      1-(∑ i, 1/(Fintype.card F:ℚ)^(f i).natDegree) ≤ lambdaPhi phi 1 ∧
      1-(phi.natDegree:ℚ)/(Fintype.card F:ℚ) ≤ lambdaPhi phi 1 := by sorry
theorem first_iteration_probability {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ell : ℕ) (s : ℕ → Fin ell → F) (hell : 0 < ell)
    (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val)) :
    1-MPProcess.tailProbability s 1=
      ENNReal.ofReal (lambdaPhi (sequenceMinpoly (F := F) s) 1:ℝ) := by sorry
end ANTLocal.Ch18
