/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Algorithm_20_6_2

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp

def B2PartialFactors {F : Type*} [Field F] (f : F[X]) (H : Finset F[X]) : Prop :=
  (∏ h ∈ H, h) = f ∧
  (∀ h ∈ H, h.Monic ∧ Squarefree h ∧ 0 < h.natDegree) ∧
  ∀ a ∈ H, ∀ b ∈ H, a ≠ b → IsCoprime a b

noncomputable def b2RoundInput {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) : FieldRAM.Input F :=
  let data := polynomialInput [Fintype.card F,r,H.card] (f :: List.ofFn g ++ H.toList)
  ⟨data.naturals, List.ofFn c ++ data.fields⟩

end ANTLocal.Ch20.Berlekamp
end
