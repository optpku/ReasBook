/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_11
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_6
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.ThinAir
/-- Small lengths are handled by the quadratic base case. -/
def blockSize (l : ℕ) : ℕ := Nat.sqrt (l/2)
def blockCount (l : ℕ) : ℕ := (l+blockSize l-1)/blockSize l
def level (l : ℕ) : ℕ := Nat.clog 2 (2*blockCount l)
noncomputable def modulus (R : Type*) [CommRing R] (l : ℕ) : R[X] := X^(2^(level l-1))+1
abbrev Extension (R : Type*) [CommRing R] (l : ℕ) := AdjoinRoot (modulus R l)
noncomputable def omega (R : Type*) [CommRing R] (l : ℕ) : Extension R l :=
  AdjoinRoot.mk (modulus R l) X
noncomputable def block {R : Type*} [CommRing R] (k i : ℕ) (g : R[X]) : R[X] :=
  ∑ j∈Finset.range k, monomial j (g.coeff (k*i+j))
noncomputable def lift {R : Type*} [CommRing R] (l : ℕ) (g : R[X]) : (Extension R l)[X] :=
  ∑ i∈Finset.range (blockCount l), monomial i
    (AdjoinRoot.mk (modulus R l) (block (blockSize l) i g))
theorem modulus_monic (R : Type*) [CommRing R] [Nontrivial R] (l : ℕ) :
    (modulus R l).Monic := by sorry
noncomputable def representative {R : Type*} [CommRing R] [Nontrivial R]
    (l : ℕ) (a : Extension R l) : R[X] := AdjoinRoot.modByMonicHom (modulus_monic R l) a
noncomputable def liftedFields {R : Type*} [CommRing R] [Nontrivial R]
    (l : ℕ) (p : (Extension R l)[X]) : List R :=
  (List.ofFn fun i : Fin (2*blockCount l-1) ↦
    List.ofFn fun j : Fin (2^(level l-1)) ↦
      (representative l (p.coeff i.val)).coeff j.val).flatten
noncomputable def recover {R : Type*} [CommRing R] [Nontrivial R]
    (l : ℕ) (p : (Extension R l)[X]) : R[X] :=
  ∑ i∈Finset.range (2*blockCount l-1), representative l (p.coeff i)*X^(blockSize l*i)
theorem source_parameters (l : ℕ) (hl : 2≤l) :
    0<blockSize l ∧ 0<blockCount l ∧
    2*blockCount l≤2^level l ∧ 2^level l<4*blockCount l ∧
    2*blockSize l-1≤2^(level l-1) := by sorry
/-- Part(a): the strong FFT root condition, not only multiplicative order. -/
theorem root_created_in_extension {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2:R)) (l : ℕ) (hl : 2≤l) :
    FFT.PrimitiveTwoPowerRoot (omega R l) (level l) ∧
      (omega R l)^(2^level l)=1 := by sorry
theorem signed_shift_finite_program :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0<C ∧
      ∀ (R : Type*) [CommRing R] [Nontrivial R] (l i : ℕ) (z : R[X]),
        2≤l → IsUnit (2:R) → i<2^level l → z.degree<(modulus R l).degree →
        ∃ out : FieldRAM.Output R, polynomialOutput out ((z*X^i)%ₘmodulus R l) ∧
          Fast.OperationsWithin code (polynomialInput [l,i] [z]) out (C*Real.sqrt l) := by sorry
/-- Part(b): ordinary FFT of the zero-padded block coefficients computes the
lifted convolution. The inverse is the explicit root power, and 2 is a unit. -/
theorem fft_lifted_product {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2:R)) (l : ℕ) (hl : 2≤l) (g h : R[X])
    (hg : g.natDegree+1≤l) (hh : h.natDegree+1≤l) :
    let a : Fin (2^level l) → Extension R l := fun i ↦ (lift l g).coeff i.val
    let b : Fin (2^level l) → Extension R l := fun i ↦ (lift l h).coeff i.val
    let c := fun i ↦ FFT.dft (level l) (omega R l) a i * FFT.dft (level l) (omega R l) b i
    ∀ i : Fin (2^level l), (lift l g*lift l h).coeff i.val =
      (Ring.inverse (2:Extension R l))^(level l)*
        FFT.dft (level l) ((omega R l)^(2^level l-1)) c i := by sorry
/-- Part(b) operational reduction: substituting any genuine polynomial multiplier
of cost M yields sqrt(l) products of length O(sqrt(l)), plus O(l len l) work.
M is tied to real executions, and is not a free declared cost. -/
theorem lifted_product_from_real_multiplier {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2:R)) (M : ℕ→ℝ) (hw : ANTLocal.IntRAM.WellBehaved M)
    (hm : Fast.MultiplicationBound R M) :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (l : ℕ) (g h : R[X]), 2≤l → g.natDegree+1≤l → h.natDegree+1≤l →
        ∃ out : FieldRAM.Output R,
          out.naturals=[] ∧ out.fields=liftedFields l (lift l g*lift l h) ∧
          Fast.OperationsWithin code (polynomialInput [l] [g,h]) out
            (C*(Nat.sqrt l+1)*M (C*(Nat.sqrt l+1))+C*l*max 1 (Nat.size l)) := by sorry
/-- Part(c): the canonical lifted coefficients contain the full unreduced block
products, so overlapping shifts reconstruct exactly; no coefficient is assumed. -/
theorem recover_product {R : Type*} [CommRing R] [Nontrivial R]
    (l : ℕ) (hl : 2≤l) (g h : R[X]) (hg : g.natDegree+1≤l) (hh : h.natDegree+1≤l) :
    recover l (lift l g*lift l h)=g*h := by sorry
theorem recovery_linear_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (R : Type*) [CommRing R] [Nontrivial R] (l : ℕ) (g h : R[X]),
        2≤l → g.natDegree+1≤l → h.natDegree+1≤l →
        ∃ out : FieldRAM.Output R, polynomialOutput out (g*h) ∧
          FieldRAM.ComputesWithWorkspace code ⟨[l],liftedFields l (lift l g*lift l h)⟩ out
            (C*l) (C*l) := by sorry
/-- Part(d): one/two recursive levels and full recursion, all attached to finite
ring programs. The constants do not depend on the coefficient ring. -/
theorem recursive_multiplication_programs :
    ∃ (one two full : FieldRAM.Program) (C beta : ℕ), 0<C ∧ 0<beta ∧
      ∀ (R : Type*) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ (l : ℕ) (g h : R[X]), 0<l → g.natDegree+1≤l → h.natDegree+1≤l →
        (∃ out : FieldRAM.Output R, polynomialOutput out (g*h) ∧
          Fast.OperationsWithin one (polynomialInput [] [g,h]) out (C*(l:ℝ)^(3/2:ℝ))) ∧
        (∃ out : FieldRAM.Output R, polynomialOutput out (g*h) ∧
          Fast.OperationsWithin two (polynomialInput [] [g,h]) out (C*(l:ℝ)^(5/4:ℝ))) ∧
        (∃ out : FieldRAM.Output R, polynomialOutput out (g*h) ∧
          Fast.OperationsWithin full (polynomialInput [] [g,h]) out (C*l*(max 1 (Nat.size l))^beta)) := by sorry
end ANTLocal.Ch17.ThinAir
