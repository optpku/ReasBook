/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
noncomputable def traceAt {E : Type*} [CommRing E] (q m : ℕ) (a : E) : E :=
  ∑ j ∈ Finset.range m, a^(q^j)
noncomputable def normAt {E : Type*} [CommRing E] (q m : ℕ) (a : E) : E :=
  ∏ j ∈ Finset.range m, a^(q^j)
def PairResidues {F : Type*} [Field F] (f : F[X]) (out : FieldRAM.Output F)
    (first second : AdjoinRoot f) : Prop :=
  ∃ g h : F[X], out.naturals=[g.natDegree+1,h.natDegree+1] ∧
    out.fields=polynomialCoefficients g ++ polynomialCoefficients h ∧
    g.degree < f.degree ∧ h.degree < f.degree ∧
    AdjoinRoot.mk f g=first ∧ AdjoinRoot.mk f h=second
theorem combined_trace_and_norm_segments :
    ∃ (traceCode normCode : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        ∀ (f u v s t : F[X]) (a : AdjoinRoot f) (m n : ℕ),
          f.Monic → 0 < f.natDegree → 0 < m → 0 < n →
          u.degree < f.degree → v.degree < f.degree → s.degree < f.degree → t.degree < f.degree →
          AdjoinRoot.mk f u=(AdjoinRoot.root f)^(Fintype.card F^m) →
          AdjoinRoot.mk f v=(AdjoinRoot.root f)^(Fintype.card F^n) →
          (AdjoinRoot.mk f s=traceAt (Fintype.card F) m a →
            AdjoinRoot.mk f t=traceAt (Fintype.card F) n a →
            ∃ out : FieldRAM.Output F,
              PairResidues f out ((AdjoinRoot.root f)^(Fintype.card F^(m+n)))
                (traceAt (Fintype.card F) (m+n) a) ∧
              FieldRAM.ComputesWithWorkspace traceCode
                (polynomialInput [m,n,Fintype.card F] [f,u,v,s,t]) out
                (C*f.natDegree^2*(Nat.sqrt f.natDegree+1))
                (C*f.natDegree*(Nat.sqrt f.natDegree+1))) ∧
          (AdjoinRoot.mk f s=normAt (Fintype.card F) m a →
            AdjoinRoot.mk f t=normAt (Fintype.card F) n a →
            ∃ out : FieldRAM.Output F,
              PairResidues f out ((AdjoinRoot.root f)^(Fintype.card F^(m+n)))
                (normAt (Fintype.card F) (m+n) a) ∧
              FieldRAM.ComputesWithWorkspace normCode
                (polynomialInput [m,n,Fintype.card F] [f,u,v,s,t]) out
                (C*f.natDegree^2*(Nat.sqrt f.natDegree+1))
                (C*f.natDegree*(Nat.sqrt f.natDegree+1))) := by sorry
theorem iterated_trace_and_norm :
    ∃ (traceCode normCode : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ (f a u : F[X]) (m : ℕ),
        f.Monic → 0 < f.natDegree → 0 < m → a.degree < f.degree → u.degree < f.degree →
        AdjoinRoot.mk f u=(AdjoinRoot.root f)^(Fintype.card F) →
        (∃ (out : FieldRAM.Output F) (g : F[X]), polynomialOutput out g ∧
          g.degree < f.degree ∧ AdjoinRoot.mk f g=traceAt (Fintype.card F) m (AdjoinRoot.mk f a) ∧
          FieldRAM.ComputesWithWorkspace traceCode (polynomialInput [m,Fintype.card F] [f,a,u]) out
            (C*f.natDegree^2*(Nat.sqrt f.natDegree+1)*Nat.size m)
            (C*f.natDegree*(Nat.sqrt f.natDegree+1))) ∧
        (∃ (out : FieldRAM.Output F) (g : F[X]), polynomialOutput out g ∧
          g.degree < f.degree ∧ AdjoinRoot.mk f g=normAt (Fintype.card F) m (AdjoinRoot.mk f a) ∧
          FieldRAM.ComputesWithWorkspace normCode (polynomialInput [m,Fintype.card F] [f,a,u]) out
            (C*f.natDegree^2*(Nat.sqrt f.natDegree+1)*Nat.size m)
            (C*f.natDegree*(Nat.sqrt f.natDegree+1))) := by sorry
end ANTLocal.Ch20
