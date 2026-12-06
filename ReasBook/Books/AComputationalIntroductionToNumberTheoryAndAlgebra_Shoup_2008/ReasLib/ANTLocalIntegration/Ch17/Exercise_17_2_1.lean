/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Theorem_17_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.EuclideanAnalogues
noncomputable def monicGcd {F : Type*} [Field F] (g h : F[X]) : F[X] :=
  let d :=  EuclideanDomain.gcd g h
  d*C d.leadingCoeff⁻¹
noncomputable def monicLcm {F : Type*} [Field F] (g h : F[X]) : F[X] :=
  let a :=  (g*h)/monicGcd g h
  a*C a.leadingCoeff⁻¹
/-- Polynomial analogue of 4.2, including zero inputs. The zero lcm is not monic;
its universal common-multiple property remains valid. -/
theorem lcm_properties {F : Type*} [Field F] (g h : F[X]) :
    g  ∣  monicLcm g h  ∧  h  ∣  monicLcm g h  ∧
    (∀ k : F[X], g  ∣  k  →  h  ∣  k  →  monicLcm g h  ∣  k)  ∧
    (monicLcm g h = 0 ↔ g = 0 ∨ h = 0)  ∧
    (g ≠ 0  →  h ≠ 0  →  (monicLcm g h).Monic) :=  by sorry
theorem lcm_algorithm {F : Type*} [Field F] :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C  ∧  ∀ g h : F[X],
      ∃ out : FieldRAM.Output F, polynomialOutput out (monicLcm g h)  ∧
        FieldRAM.ComputesWithWorkspace code (polynomialInput [] [g,h]) out
          (C*(g.natDegree+1)*(h.natDegree+1)) (C*(g.natDegree+h.natDegree+2)) :=  by sorry
/-- Analogues of 4.3 and 4.8. Division by a nonzero common divisor preserves
all quotients and both Bezout coefficient sequences, with remainders scaled. -/
theorem divided_run {F : Type*} [Field F] (g h d : F[X]) (hd : d ≠ 0)
    (hdg : d ∣ g) (hdh : d ∣ h) (l : ℕ) (r q : ℕ → F[X])
    (ht : EuclideanTrace g h l r q) :
    EuclideanTrace (g/d) (h/d) l (fun i ↦ r i/d) q  ∧
      (∀ i, i ≤ l+1  →  (g/d)*bezoutS q i+(h/d)*bezoutT q i = r i/d) :=  by sorry
/-- The degree analogue of 4.4 measures the original run, not a fictitious
scaled cost or a logarithm of the coefficient length. -/
theorem refined_gcd_cost {F : Type*} [Field F] :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C  ∧
      ∀ g h : F[X], g ≠ 0  →  h ≠ 0  →  h.degree ≤ g.degree  →
        ∃ out : FieldRAM.Output F, polynomialOutput out (monicGcd g h)  ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [] [g,h]) out
            (C*((g/monicGcd g h).natDegree+1)*(h.natDegree+1))
            (C*(g.natDegree+h.natDegree+2)) :=  by sorry
/-- Polynomial analogue of Fibonacci worst cases (4.5): linear degree decay
makes the division-count bound tight, rather than logarithmic in degree. -/
theorem worst_case_divisions {F : Type*} [Field F] (l : ℕ) (hl : 0<l) :
    ∃ (g h : F[X]) (r q : ℕ → F[X]), g.natDegree = l  ∧  h.natDegree = l-1  ∧
      EuclideanTrace g h l r q  ∧  ∀ i, 1 ≤ i  →  i ≤ l  →  q i = X :=  by sorry
end ANTLocal.Ch17.EuclideanAnalogues
