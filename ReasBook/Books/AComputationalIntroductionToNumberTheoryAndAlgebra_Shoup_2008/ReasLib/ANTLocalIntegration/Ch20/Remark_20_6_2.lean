/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3
@[expose] public section
open Polynomial
namespace ANTLocal.Ch20.Berlekamp
noncomputable def coordinateValue {F : Type*} [Field F] (f : F[X])
    (v : Fin f.natDegree → F) : AdjoinRoot f :=
  AdjoinRoot.mk f (∑ i, Polynomial.monomial i.val (v i))
noncomputable def rowNullSpace {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    Submodule F (Fin f.natDegree → F) := LinearMap.ker (ANTLocal.Ch18.rowAction (matrixQ f))
theorem nullspace_basis_transfer {F : Type*} [Field F] [Fintype F] (f : F[X])
    (hf : f.Monic) (hdegree : 0 < f.natDegree) :
    ∃ e : rowNullSpace f ≃ₗ[F] fixedSubalgebra f,
      ∀ v : rowNullSpace f, ((e v : fixedSubalgebra f) : AdjoinRoot f)=coordinateValue f v := by sorry
theorem nullity_discovers_factor_count {F : Type*} [Field F] [Fintype F]
    (r : ℕ) (g : Fin r → F[X])
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hd : Function.Injective g) :
    Module.finrank F (fixedSubalgebra (∏ i, g i))=r ∧
      Module.finrank F (rowNullSpace (∏ i, g i))=r := by sorry
theorem basis_vector_coordinates {F : Type*} [Field F] [Fintype F] (f : F[X])
    (hf : f.Monic) (hdegree : 0 < f.natDegree) (r : ℕ)
    (v : Module.Basis (Fin r) F (rowNullSpace f)) :
    ∃ b : Module.Basis (Fin r) F (fixedSubalgebra f),
      ∀ i, ((b i : fixedSubalgebra f) : AdjoinRoot f)=coordinateValue f (v i) := by sorry
end ANTLocal.Ch20.Berlekamp
