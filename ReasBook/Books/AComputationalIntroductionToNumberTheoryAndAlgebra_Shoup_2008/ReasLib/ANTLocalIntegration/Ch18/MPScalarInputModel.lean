/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarReconstruction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
import Mathlib.Tactic

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

theorem coefficients_get (p : F[X]) (i : ℕ) :
    (polynomialCoefficients p)[i]?.getD 0=p.coeff i := by
  classical
  by_cases h : i<p.natDegree+1
  · simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos h,Option.getD_some]
  · rw [List.getElem?_eq_none (by simp [polynomialCoefficients];omega)]
    simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]

theorem pair_input_fields (a b : F[X]) (i : ℕ) :
    (FieldRAM.initial (polynomialInput [] [a,b])).fields i =
      if i<a.natDegree+1 then a.coeff i else b.coeff (i-(a.natDegree+1)) := by
  classical
  simp only [FieldRAM.initial,polynomialInput,List.nil_append,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  by_cases h : i<a.natDegree+1
  · rw [List.getElem?_append_left (by simp [polynomialCoefficients];omega),coefficients_get,if_pos h]
  · rw [List.getElem?_append_right (by simp [polynomialCoefficients];omega),if_neg h]
    simpa [polynomialCoefficients] using coefficients_get b (i-(a.natDegree+1))

theorem reversed_width (K : ℕ) (z : ℕ → F) :
    (MPScalar.reversedSamples K z).natDegree < max 1 (2*K) := by
  classical
  by_cases zero : K=0
  · subst K; simp [MPScalar.reversedSamples]
  · have pos : 1≤2*K := by omega
    have eq : max 1 (2*K)=2*K := max_eq_right pos
    rw [eq]
    exact ofFn_natDegree_lt pos _

theorem reversed_zero_above (K : ℕ) (z : ℕ → F) (i : ℕ) (hi : 2*K ≤ i) :
    (MPScalar.reversedSamples K z).coeff i=0 := by
  classical
  exact ofFn_coeff_eq_zero_of_ge _ hi

/-- A padded even tape is the exact dense two-polynomial input after trimming
only the trailing zero coefficients of the reversed sample polynomial. -/
theorem scalar_fields (K : ℕ) (z : ℕ → F) (m : ℕ → F)
    (low : ∀ i<2*K+1, m (2*i)=if i=2*K then 1 else 0)
    (sample : ∀ i<2*K, m (2*(2*K+1+i))=(MPScalar.reversedSamples K z).coeff i)
    (upper : ∀ i, 4*K+1 ≤ i → m (2*i)=0) :
    ∀ i, m (2*i)=(FieldRAM.initial (polynomialInput []
      [(X : F[X])^(2*K),MPScalar.reversedSamples K z])).fields i := by
  classical
  intro i
  rw [pair_input_fields,natDegree_X_pow]
  by_cases h : i<2*K+1
  · rw [if_pos h,low i h]
    simp [coeff_X_pow]
  · rw [if_neg h]
    by_cases less : i-(2*K+1)<2*K
    · have eq : i=2*K+1+(i-(2*K+1)) := by omega
      simpa only [←eq] using sample (i-(2*K+1)) less
    · rw [upper i (by omega),reversed_zero_above K z _ (by omega)]

end ANTLocal.Ch18.MPReal
end
