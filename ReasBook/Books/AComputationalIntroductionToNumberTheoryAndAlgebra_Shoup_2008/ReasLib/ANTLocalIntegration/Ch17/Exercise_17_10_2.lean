/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_7_2
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.Fast
/-- Matrix-exponent hypothesis is a real finite matrix-multiplication program,
including over general commutative coefficient rings. -/
def RingMatrixBound (R : Type*) [CommRing R] (omega : ℝ) : Prop :=
  ∃ (code : FieldRAM.Program) (C : ℝ), 0<C ∧
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), 0<n →
      ∃ out : FieldRAM.Output R, out.naturals=[] ∧
        out.fields=ANTLocal.Ch18.matrixFields (A*B) ∧
        OperationsWithin code ⟨[n],ANTLocal.Ch18.matrixFields A++ANTLocal.Ch18.matrixFields B⟩
          out (C*(n:ℝ)^omega)
theorem brent_kung_modular_composition {R : Type*} [CommRing R] [Nontrivial R]
    (omega : ℝ) (hw : 2<omega) (hm : RingMatrixBound R omega) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0<C ∧
      ∀ f g h : R[X], ∀ hu : IsUnit f.leadingCoeff, 0<f.natDegree →
        g.degree<f.degree → h.degree<f.degree →
        ∃ out : FieldRAM.Output R, polynomialOutput out ((g.comp h)%ₘ(hu.unit⁻¹ • f)) ∧
          OperationsWithin code (polynomialInput [] [f,g,h]) out
            (C*(f.natDegree:ℝ)^((omega+1)/2)) := by sorry
theorem available_matrix_exponent {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ omega : ℝ, 2<omega ∧ (omega+1)/2<(17/10:ℝ) ∧ RingMatrixBound R omega := by sorry
end ANTLocal.Ch17.Fast
