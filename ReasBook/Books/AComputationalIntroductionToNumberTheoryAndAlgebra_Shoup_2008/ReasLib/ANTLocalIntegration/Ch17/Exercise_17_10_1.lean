/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
public import Mathlib.Algebra.Polynomial.FieldDivision
/-! Source §17.7 notes: five actual finite-program bounds. Multiplication is
valid over an arbitrary commutative ring, without a unit-2 or root-of-unity
hypothesis; the other four algorithms are over fields. Counts are field/ring
operations under FieldRAM's explicit execution semantics, not bit complexity. -/
@[expose] public section
noncomputable section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.FastNotes

def len (ell : ℕ) : ℕ := max 1 (Nat.size ell)
def multiplicationRate (ell : ℕ) : ℝ :=
  (ell:ℝ)*(len ell:ℝ)*(len (len ell):ℝ)
def euclideanRate (ell : ℕ) : ℝ :=
  (ell:ℝ)*(len ell:ℝ)^2*(len (len ell):ℝ)

def monicGCD {F : Type*} [Field F] (f g : F[X]) : F[X] := by
  classical
  exact EuclideanDomain.gcd f g * Polynomial.C (EuclideanDomain.gcd f g).leadingCoeff⁻¹

def TripleOutput {F : Type*} [Field F] (out : FieldRAM.Output F) (r s t : F[X]) : Prop :=
  out.naturals = [r.natDegree+1,s.natDegree+1,t.natDegree+1] ∧
    out.fields = polynomialCoefficients r ++ polynomialCoefficients s ++ polynomialCoefficients t

def ReconstructionSolution {F : Type*} [Field F] (f h : F[X])
    (rBound tBound : ℕ) (r s t : F[X]) : Prop :=
  r = f*s+h*t ∧ r.degree < (rBound : WithBot ℕ) ∧ t ≠ 0 ∧ t.natDegree ≤ tBound

/-- General-ring multiplication: no `IsUnit (2:R)` or supplied roots of unity.
The program is finite and its bound counts executed ring operations. -/
theorem general_ring_fast_multiplication {R : Type*} [CommRing R] :
    ∃ code : FieldRAM.Program, ∃ A : ℝ, 0 < A ∧ ∀ ell : ℕ, 1 ≤ ell →
      ∀ f g : R[X], f.natDegree+1 ≤ ell → g.natDegree+1 ≤ ell →
        ∃ out : FieldRAM.Output R, polynomialOutput out (f*g) ∧
          Fast.OperationsWithin code (polynomialInput [ell] [f,g]) out
            (A*multiplicationRate ell) := by sorry

/-- Fast Euclidean algorithm computes the monic gcd; it does not output an
unnecessarily quadratic-size list of every intermediate remainder. -/
theorem fast_euclidean_algorithm {F : Type*} [Field F] :
    ∃ code : FieldRAM.Program, ∃ A : ℝ, 0 < A ∧ ∀ ell : ℕ, 1 ≤ ell →
      ∀ f g : F[X], f.natDegree+1 ≤ ell → g.natDegree+1 ≤ ell →
        ∃ out : FieldRAM.Output F, polynomialOutput out (monicGCD f g) ∧
          Fast.OperationsWithin code (polynomialInput [ell] [f,g]) out
            (A*euclideanRate ell) := by sorry

/-- Fast extended Euclidean algorithm, including concrete encoded Bezout data. -/
theorem fast_extended_euclidean_algorithm {F : Type*} [Field F] :
    ∃ code : FieldRAM.Program, ∃ A : ℝ, 0 < A ∧ ∀ ell : ℕ, 1 ≤ ell →
      ∀ f g : F[X], f.natDegree+1 ≤ ell → g.natDegree+1 ≤ ell →
        ∃ (out : FieldRAM.Output F) (s t : F[X]), f*s+g*t = monicGCD f g ∧
          TripleOutput out (monicGCD f g) s t ∧
          Fast.OperationsWithin code (polynomialInput [ell] [f,g]) out
            (A*euclideanRate ell) := by sorry

/-- Fast effective CRT: source nonconstant pairwise-coprime moduli; ell bounds
one plus the total degree. Both interpolation congruences and uniqueness remain. -/
theorem fast_chinese_remaindering {F : Type*} [Field F] :
    ∃ code : FieldRAM.Program, ∃ A : ℝ, 0 < A ∧ ∀ ell k : ℕ, 1 ≤ ell →
      ∀ f g : Fin k → F[X],
        (∀ i, 0 < (f i).natDegree) →
        (∀ i j, i ≠ j → IsCoprime (f i) (f j)) →
        (∀ i, (g i).degree < (f i).degree) →
        (∑ i, (f i).natDegree)+1 ≤ ell →
        ∃ (out : FieldRAM.Output F) (result : F[X]),
          result.degree < (∏ i, f i).degree ∧
          (∀ i, f i ∣ result-g i) ∧
          (∀ q : F[X], q.degree < (∏ i, f i).degree →
            (∀ i, f i ∣ q-g i) → q = result) ∧
          polynomialOutput out result ∧
          Fast.OperationsWithin code
            (polynomialInput [ell,k] (List.ofFn f ++ List.ofFn g)) out
            (A*euclideanRate ell) := by sorry

/-- Fast rational-function reconstruction. Failure is reported exactly when no
bounded solution exists. On success the primitive EEA triple represents EVERY
bounded solution by a common nonzero polynomial factor, as in Theorem17.8.
The denominator is nonzero; numerator/denominator need not be coprime when h
is not a unit modulo f, so no such false extra hypothesis is imposed. -/
theorem fast_rational_function_reconstruction {F : Type*} [Field F] :
    ∃ code : FieldRAM.Program, ∃ A : ℝ, 0 < A ∧
      ∀ (ell rBound tBound : ℕ) (f h : F[X]), 1 ≤ ell → f ≠ 0 →
        f.natDegree+1 ≤ ell → h.degree < f.degree → rBound+tBound ≤ f.natDegree →
        ∃ out : FieldRAM.Output F,
          ((out.naturals = [0] ∧ out.fields = [] ∧
            ¬ ∃ r s t : F[X], ReconstructionSolution f h rBound tBound r s t) ∨
           (∃ r0 s0 t0 : F[X], ReconstructionSolution f h rBound tBound r0 s0 t0 ∧
            IsCoprime s0 t0 ∧ t0.Monic ∧
            out.naturals = [1,r0.natDegree+1,s0.natDegree+1,t0.natDegree+1] ∧
            out.fields = polynomialCoefficients r0 ++ polynomialCoefficients s0 ++ polynomialCoefficients t0 ∧
            (∀ r s t : F[X], ReconstructionSolution f h rBound tBound r s t →
              ∃ q : F[X], q ≠ 0 ∧ r = r0*q ∧ s = s0*q ∧ t = t0*q))) ∧
          Fast.OperationsWithin code (polynomialInput [ell,rBound,tBound] [f,h]) out
            (A*euclideanRate ell) := by sorry
end ANTLocal.Ch17.FastNotes
end
