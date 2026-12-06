/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Proposition_20_5_2
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace ANTLocal.Ch20.EqualDegreeOutput

open Polynomial
open scoped Classical

variable {F : Type*} [Field F]

/-- The same coefficient vector written by the uniform-draw block, viewed as
its residue class in the quotient by a monic modulus. -/
noncomputable def coefficientResidueEquiv {g : F[X]} (monic : g.Monic) :
    (Fin g.natDegree → F) ≃ AdjoinRoot g :=
  (AdjoinRoot.powerBasisAux' monic).equivFun.symm.toEquiv

theorem coefficientResidueEquiv_apply {g : F[X]} (monic : g.Monic)
    (a : Fin g.natDegree → F) :
    coefficientResidueEquiv monic a = AdjoinRoot.mk g (ANTLocal.Ch18.boundedPolynomial a) := by
  calc
    _ = (AdjoinRoot.powerBasisAux' monic).repr.symm
        ((Finsupp.equivFunOnFinite (α := Fin g.natDegree) (M := F)).symm a) := rfl
    _ = _ := by
      rw [AdjoinRoot.powerBasisAux'_repr_symm_apply]
      simp [ANTLocal.Ch18.boundedPolynomial, Polynomial.C_mul_X_pow_eq_monomial]

@[implicit_reducible] noncomputable def residueFintype [Fintype F] {g : F[X]} (monic : g.Monic) :
    Fintype (AdjoinRoot g) :=
  Fintype.ofEquiv (Fin g.natDegree → F) (coefficientResidueEquiv monic)

theorem residueFintype_card [Fintype F] {g : F[X]} (monic : g.Monic) :
    @Fintype.card _ (residueFintype monic) = (Fintype.card F)^g.natDegree := by
  letI : Fintype (AdjoinRoot g) := residueFintype monic
  rw [← Fintype.card_congr (coefficientResidueEquiv monic)]
  simp [Fintype.card_pi]

noncomputable def factorResidueEquiv {I : Type*} [Fintype I] (p : I → F[X])
    (cop : Pairwise fun i j => IsCoprime (p i) (p j)) :
    AdjoinRoot (∏ i,p i) ≃+* ∀ i, AdjoinRoot (p i) := by
  let J : I → Ideal F[X] := fun i => Ideal.span {p i}
  have id : (⨅ i,J i) = Ideal.span {∏ i,p i} := Ideal.iInf_span_singleton cop
  have cp : Pairwise fun i j => IsCoprime (J i) (J j) := fun i j ne =>
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (cop ne)
  exact (Ideal.quotEquivOfEq id.symm).trans (Ideal.quotientInfRingEquivPiQuotient J cp)

theorem factorResidueEquiv_mk {I : Type*} [Fintype I] (p : I → F[X])
    (cop : Pairwise fun i j => IsCoprime (p i) (p j))
    (a : F[X]) (i : I) :
    factorResidueEquiv p cop (AdjoinRoot.mk (∏ j,p j) a) i = AdjoinRoot.mk (p i) a := by
  change Ideal.quotientInfToPiQuotient (fun j => Ideal.span {p j})
    (Ideal.quotEquivOfEq (Ideal.iInf_span_singleton cop).symm
      (Ideal.Quotient.mk (Ideal.span {∏ j,p j}) a)) i = _
  rw [Ideal.quotEquivOfEq_mk, Ideal.quotientInfToPiQuotient_mk']
  rfl

/-- Pairwise coprime monic factors transport the coefficient vector to the
full tuple of quotient coordinates bijectively. -/
noncomputable def sampledResiduesEquiv {I : Type*} [Fintype I] (p : I → F[X])
    (monic : ∀ i, (p i).Monic) (cop : Pairwise fun i j => IsCoprime (p i) (p j)) :
    (Fin (∏ i,p i).natDegree → F) ≃ ∀ i, AdjoinRoot (p i) :=
  (coefficientResidueEquiv (Polynomial.monic_prod_of_monic _ _ fun i _ => monic i)).trans
    (factorResidueEquiv p cop).toEquiv

theorem sampledResiduesEquiv_apply {I : Type*} [Fintype I] (p : I → F[X])
    (monic : ∀ i, (p i).Monic) (cop : Pairwise fun i j => IsCoprime (p i) (p j))
    (a : Fin (∏ i,p i).natDegree → F) (i : I) :
    sampledResiduesEquiv p monic cop a i = AdjoinRoot.mk (p i) (ANTLocal.Ch18.boundedPolynomial a) := by
  simp [sampledResiduesEquiv,coefficientResidueEquiv_apply,factorResidueEquiv_mk]

end ANTLocal.Ch20.EqualDegreeOutput
end
