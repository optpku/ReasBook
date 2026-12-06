/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_3_4
@[expose] public section
open scoped Classical
open Polynomial
namespace ANTLocal.Ch20
noncomputable def monicGCD {F : Type*} [Field F] [DecidableEq F] (a b : F[X]) : F[X] :=
  let d := EuclideanDomain.gcd a b
  d*C d.leadingCoeff⁻¹
noncomputable def polynomialProbability (F : Type*) [Field F] [Fintype F]
    (ell : ℕ) (event : F[X] → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin ell → F ↦
    event (ANTLocal.Ch18.boundedPolynomial a))).card:ℚ)/(Fintype.card F)^ell
noncomputable def binaryTracePolynomial {F : Type*} [Field F] (w k : ℕ) : F[X] :=
  ∑ j ∈ Finset.range (w*k), X^(2^j)
theorem gcd_selects_factors {F : Type*} [Field F] [DecidableEq F] {r : ℕ}
    (f : Fin r → F[X]) (hf : ∀ i, (f i).Monic ∧ Irreducible (f i))
    (hd : Function.Injective f) (g : F[X]) :
    monicGCD g (∏ i, f i)=∏ i, if f i ∣ g then f i else 1 := by sorry
theorem binary_trace_independent_splits {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (w k r : ℕ) (hw : 0 < w) (hk : 0 < k) (hr : 2 ≤ r)
    (hq : Fintype.card F=2^w) (f : Fin r → F[X])
    (hf : ∀ i, (f i).Monic ∧ Irreducible (f i) ∧ (f i).natDegree=k)
    (hd : Function.Injective f) :
    (∀ b : Fin r → F[X], (∀ i, (b i).degree < (k:WithBot ℕ)) →
      polynomialProbability F (∏ i, f i).natDegree
        (fun a ↦ ∀ i, f i ∣ a-b i)=1/(Fintype.card F:ℚ)^(k*r)) ∧
    (∀ a : F[X], ∀ i, f i ∣ (binaryTracePolynomial w k).comp a ∨
      f i ∣ (binaryTracePolynomial w k).comp a-1) ∧
    (∀ mask : Fin r → Bool,
      polynomialProbability F (∏ i, f i).natDegree
        (fun a ↦ ∀ i, f i ∣ (binaryTracePolynomial w k).comp a ↔ mask i=true)=1/(2:ℚ)^r) ∧
    polynomialProbability F (∏ i, f i).natDegree
      (fun a ↦ let d := monicGCD ((binaryTracePolynomial w k).comp a) (∏ i, f i)
        d=1 ∨ d=∏ i, f i)=2/(2:ℚ)^r ∧
    polynomialProbability F (∏ i, f i).natDegree
      (fun a ↦ let d := monicGCD ((binaryTracePolynomial w k).comp a) (∏ i, f i)
        d=1 ∨ d=∏ i, f i) ≤ 1/2 := by sorry
end ANTLocal.Ch20
