/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_2
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
@[expose] public section
noncomputable section
open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical
namespace ANTLocal.Ch20.Berlekamp
attribute [local instance] Classical.propDecidable

/-- The actual independent uniform draws c_1,...,c_r in the coefficient field. -/
def sourceCoefficientLaw (F : Type*) [Field F] [Fintype F] (r : ℕ) : PMF (Fin r → F) :=
  PMF.uniformOfFintype (Fin r → F)

/-- The sample is a linear combination of the supplied genuine Berlekamp basis. -/
def sourceBasisSample {F : Type*} [Field F] [Fintype F] {f : F[X]} {r : ℕ}
    (b : Module.Basis (Fin r) F (fixedSubalgebra f)) (c : Fin r → F) : fixedSubalgebra f :=
  ∑ i, c i • b i

/-- Canonical polynomial representatives in degree less than deg(f). -/
def sourceBasisRepresentative {F : Type*} [Field F] [Fintype F] {f : F[X]} {r : ℕ}
    (hf : f.Monic) (b : Module.Basis (Fin r) F (fixedSubalgebra f)) (i : Fin r) : F[X] :=
  AdjoinRoot.modByMonicHom hf (b i : AdjoinRoot f)

def sourceBasisPolynomial {F : Type*} [Field F] [Fintype F] {f : F[X]} {r : ℕ}
    (hf : f.Monic) (b : Module.Basis (Fin r) F (fixedSubalgebra f)) (c : Fin r → F) : F[X] :=
  ∑ i, C (c i) * sourceBasisRepresentative hf b i

theorem source_basis_polynomial_residue {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {r : ℕ} (hf : f.Monic)
    (b : Module.Basis (Fin r) F (fixedSubalgebra f)) (c : Fin r → F) :
    AdjoinRoot.mk f (sourceBasisPolynomial hf b c) =
      (sourceBasisSample b c : AdjoinRoot f) := by sorry

/-- Genuine quotient reduction: the canonical representative is reduced modulo the divisor. -/
def sourceQuotientReduction {F : Type*} [Field F] [Fintype F]
    (f h : F[X]) (hf : f.Monic) (hdiv : h ∣ f) : AdjoinRoot f →ₐ[F] AdjoinRoot h where
  toFun a := AdjoinRoot.mk h (AdjoinRoot.modByMonicHom hf a)
  map_zero' := by sorry
  map_one' := by sorry
  map_add' := by sorry
  map_mul' := by sorry
  commutes' := by sorry

theorem source_reduction_mk {F : Type*} [Field F] [Fintype F]
    (f h : F[X]) (hf : f.Monic) (hdiv : h ∣ f) (a : F[X]) :
    sourceQuotientReduction f h hf hdiv (AdjoinRoot.mk f a) = AdjoinRoot.mk h a := by sorry

/-- In an irreducible component a Frobenius-fixed value is a unique constant from F. -/
theorem source_irreducible_constant {F : Type*} [Field F] [Fintype F]
    (f h : F[X]) (hf : f.Monic) (hh : h.Monic ∧ Irreducible h) (hdiv : h ∣ f)
    (a : fixedSubalgebra f) :
    ∃! z : F, algebraMap F (AdjoinRoot h) z =
      sourceQuotientReduction f h hf hdiv (a : AdjoinRoot f) := by sorry

/-- A CRT coordinate is the actual quotient residue's constant value, not a basis coefficient. -/
def sourceIrreducibleCoordinate {F : Type*} [Field F] [Fintype F]
    (f h : F[X]) (hf : f.Monic) (hh : h.Monic ∧ Irreducible h) (hdiv : h ∣ f)
    (a : fixedSubalgebra f) : F :=
  Classical.choose (source_irreducible_constant f h hf hh hdiv a).exists

theorem source_irreducible_coordinate_spec {F : Type*} [Field F] [Fintype F]
    (f h : F[X]) (hf : f.Monic) (hh : h.Monic ∧ Irreducible h) (hdiv : h ∣ f)
    (a : fixedSubalgebra f) :
    algebraMap F (AdjoinRoot h) (sourceIrreducibleCoordinate f h hf hh hdiv a) =
      sourceQuotientReduction f h hf hdiv (a : AdjoinRoot f) := by sorry

/-- Finite uniform law on the actual fixed subalgebra, obtained from the finite polynomial quotient. -/
@[reducible] def sourceFixedFintype {F : Type*} [Field F] [Fintype F] (f : F[X]) (hf : f.Monic) :
    Fintype (fixedSubalgebra f) := by
  classical
  letI : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin f.natDegree → F) (AdjoinRoot.powerBasisAux' hf).equivFun.symm.toEquiv
  exact Fintype.ofInjective (fun a : fixedSubalgebra f => (a : AdjoinRoot f)) Subtype.val_injective

def sourceUniformFixed {F : Type*} [Field F] [Fintype F] (f : F[X]) (hf : f.Monic) :
    PMF (fixedSubalgebra f) := by
  letI := sourceFixedFintype f hf
  exact PMF.uniformOfFintype (fixedSubalgebra f)

/-- The same polynomial sample is reduced modulo h. Its membership follows from h|f. -/
def sourcePartialSample {F : Type*} [Field F] [Fintype F] {f : F[X]} {r : ℕ}
    (hf : f.Monic) (b : Module.Basis (Fin r) F (fixedSubalgebra f))
    (h : F[X]) (hdiv : h ∣ f) (c : Fin r → F) : fixedSubalgebra h :=
  ⟨AdjoinRoot.mk h (sourceBasisPolynomial hf b c), by sorry⟩

/-- A genuine finite product of possibly different component PMFs. -/
def sourceDependentProductLaw {ι : Type*} [Fintype ι] {S : ι → Type*}
    (p : ∀ i, PMF (S i)) : PMF (∀ i, S i) :=
  ⟨fun a => ∏ i, p i (a i), by sorry⟩

/-- The source M_1: absolute binary trace, or the odd-characteristic quadratic splitter. -/
def sourceBasisSplitter (F : Type*) [Field F] [Fintype F] : F[X] :=
  if ringChar F = 2 then ANTLocal.Ch20.binaryTracePolynomial (Nat.log 2 (Fintype.card F)) 1
  else X^((Fintype.card F-1)/2)-1

def sourceBasisSplit {F : Type*} [Field F] [Fintype F] {f : F[X]} {r : ℕ}
    (hf : f.Monic) (b : Module.Basis (Fin r) F (fixedSubalgebra f)) (c : Fin r → F) : F[X] :=
  ANTLocal.Ch20.monicGCD ((sourceBasisSplitter F).comp (sourceBasisPolynomial hf b c)) f

/-- Exact probability on the actual uniform coefficient sample, as a rational finite count. -/
def sourceCoefficientProbability (F : Type*) [Field F] [Fintype F] (r : ℕ)
    (event : (Fin r → F) → Prop) : ℚ :=
  ((Finset.univ.filter event).card : ℚ) / (Fintype.card F)^r

end ANTLocal.Ch20.Berlekamp

namespace ANTLocal.Ch20.Berlekamp
/-- Simultaneous genuine CRT component constants of the actual basis sample. -/
noncomputable def sourceIrreducibleSample {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (g : Fin r → F[X]) (hg : ∀ i, (g i).Monic ∧ Irreducible (g i))
    (b : Module.Basis (Fin r) F (fixedSubalgebra (∏ i, g i)))
    (c : Fin r → F) (i : Fin r) : F :=
  sourceIrreducibleCoordinate (∏ j, g j) (g i) (by sorry) (hg i) (by sorry)
    (sourceBasisSample b c)

/-- The actual common-polynomial sample reduced in every current factor quotient. -/
noncomputable def sourcePartialFamily {F : Type*} [Field F] [Fintype F]
    {κ : Type*} [Fintype κ] {f : F[X]} {r : ℕ}
    (hf : f.Monic) (b : Module.Basis (Fin r) F (fixedSubalgebra f))
    (h : κ → F[X]) (hprod : ∏ i, h i = f) (c : Fin r → F) :
    ∀ i, fixedSubalgebra (h i) :=
  fun i => sourcePartialSample hf b (h i) (by sorry) c
end ANTLocal.Ch20.Berlekamp

namespace ANTLocal.Ch20.Berlekamp
/-- The finite-count probability is exactly the mass under the real coefficient PMF. -/
theorem source_coefficient_probability {F : Type*} [Field F] [Fintype F] (r : ℕ)
    (event : (Fin r → F) → Prop) :
    (sourceCoefficientLaw F r).toOuterMeasure {c | event c} =
      ENNReal.ofReal (sourceCoefficientProbability F r event : ℝ) := by sorry

/-- Evaluating M_1 in the quotient and taking its canonical representative gives
this remainder; reducing it does not change the monic gcd with f. -/
theorem source_basis_split_canonical_remainder {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {r : ℕ} (hf : f.Monic)
    (b : Module.Basis (Fin r) F (fixedSubalgebra f)) (c : Fin r → F) :
    sourceBasisSplit hf b c = ANTLocal.Ch20.monicGCD
      (((sourceBasisSplitter F).comp (sourceBasisPolynomial hf b c)) %ₘ f) f := by sorry
end ANTLocal.Ch20.Berlekamp
