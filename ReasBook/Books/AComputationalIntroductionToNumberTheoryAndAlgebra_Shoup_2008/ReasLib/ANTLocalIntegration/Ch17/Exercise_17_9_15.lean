/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Basic
@[expose] public section
open scoped Classical ENNReal
open Polynomial
namespace ANTLocal.Ch17.IntegerFFT
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, (Real.log t)⁻¹
noncomputable def primesInProgression (x : ℝ) (d a : ℕ) : ℕ :=
  ((Finset.range (⌊x⌋₊+1)).filter fun p ↦ p.Prime ∧ p≡a [MOD d]).card
/-- Literal Conjecture5.22, including the two-sided error, not just an upper
bound for prime counts. It is a hypothesis, never an asserted axiom. -/
def Conjecture522 : Prop := ∀ (x : ℝ) (a d : ℕ), 2≤x → 2≤d → a.Coprime d →
  |(primesInProgression x d a:ℝ)-li x/(Nat.totient d:ℝ)| ≤
    Real.sqrt x*(Real.log x+2*Real.log d)
def PolynomialPrimalityTest : Prop :=
  ∃ (code : IntRAM.Program) (C d S e : ℕ), 0<C ∧
    ∀ a : ℕ, IntRAM.ComputesWithin code [a] [if a.Prime then 1 else 0]
      (C*(max 1 (Nat.size a))^d) S e
def k (l : ℕ) : ℕ := max 1 (Nat.size l)
def m (l : ℕ) : ℕ := (l+k l-1)/k l
def n (l : ℕ) : ℕ := Nat.clog 2 (2*m l)
noncomputable def digitPolynomial (l a : ℕ) : ℤ[X] :=
  ∑ i∈Finset.range (m l), monomial i ((a/2^(k l*i))%2^(k l):ℕ)
noncomputable def convolution (l a b : ℕ) : List ℤ :=
  List.ofFn fun i : Fin (2*m l-1) ↦ (digitPolynomial l a*digitPolynomial l b).coeff i.val
noncomputable def assemble (l : ℕ) (c : List ℤ) : ℤ :=
  ∑ i∈Finset.range c.length, c.getD i 0*(2^k l)^i
def PrimeRoot (l D : ℕ) (out : List ℤ) : Prop :=
  ∃ p w : ℕ, out=[p,w] ∧ p.Prime ∧ p≡1 [MOD 2^n l] ∧
    2^(2*k l)*m l<p ∧ p≤l^D ∧ w<p ∧ IsPrimitiveRoot (w:ZMod p) (2^n l)
/-- The generator is a subroutine of an l-bit-input computation. Its permitted
word size is O(log l), even though its explicit parameter l has only log l bits.
This budget only bounds actual reachable stores; all run steps remain charged. -/
def ExpectedWithWordBudget (code : RandomIntRAM.Program) (input : List ℤ)
    (spec : List ℤ→Prop) (bound : ℝ≥0∞) (l C d : ℕ) : Prop :=
  RandomIntRAM.NoOracle code ∧
  RandomIntRAM.outcomeProbability code RandomIntRAM.noOracles input spec=1 ∧
  RandomIntRAM.expectedTime code RandomIntRAM.noOracles input≤bound ∧
  ∀ fuel s, s∈(RandomIntRAM.run code RandomIntRAM.noOracles input fuel).support →
    ∀ cell, (s.core.memory cell).natAbs≤C*(l+1)^d
/-- Part(a), actual random-bit prime/root search, expected poly(log l) time. -/
theorem generate_prime_and_root (hc : Conjecture522) (ht : PolynomialPrimalityTest) :
    ∃ (code : RandomIntRAM.Program) (C d D S e L : ℕ), 0<C ∧ 2≤L ∧
      ∀ l : ℕ, L≤l → ExpectedWithWordBudget code [l] (PrimeRoot l D)
        (C*(max 1 (Nat.size l))^d) l S e := by sorry
/-- Part(b): for any supplied polynomial-size prime/root, a real finite RAM
computes all FFT convolution coefficients in linear time. Coefficients fit below
p, so their least nonnegative residues are their exact integer values. -/
theorem fft_convolution_linear (D : ℕ) :
    ∃ (code : IntRAM.Program) (C S e : ℕ), 0<C ∧
      ∀ l p w a b : ℕ, 2≤l → p.Prime → p≤l^D → 2^(2*k l)*m l<p →
        IsPrimitiveRoot (w:ZMod p) (2^n l) →
        Nat.size a≤l → Nat.size b≤l →
        IntRAM.ComputesWithin code [l,p,w,a,b] (convolution l a b) (C*l) S e := by sorry
/-- Part(c): carry propagation recovers a*b, without the false extra bound
ab<2^(k(2m-1)) imposed by the old template. -/
theorem assembly_correct (l a b : ℕ) (hl : 2≤l) (ha : Nat.size a≤l) (hb : Nat.size b≤l) :
    assemble l (convolution l a b)=(a*b:ℕ) := by sorry
theorem assembly_linear :
    ∃ (code : IntRAM.Program) (C S e : ℕ), 0<C ∧
      ∀ l a b : ℕ, 2≤l → Nat.size a≤l → Nat.size b≤l →
        IntRAM.ComputesWithin code ((l:ℤ)::convolution l a b) [a*b] (C*l) S e := by sorry
/-- Part(d), Las Vegas multiplication on the stated unit-cost word RAM.
No oracle supplies the prime, the root, the product, or an arbitrary answer. -/
theorem expected_linear_multiplication (hc : Conjecture522) (ht : PolynomialPrimalityTest) :
    ∃ (code : RandomIntRAM.Program) (C S e : ℕ), 0<C ∧
      ∀ l a b : ℕ, 2≤l → Nat.size a≤l → Nat.size b≤l →
        ExpectedWithWordBudget code [l,a,b] (fun out ↦ out=[(a*b:ℕ)]) (C*l) l S e := by sorry
end ANTLocal.Ch17.IntegerFFT
