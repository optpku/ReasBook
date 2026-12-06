/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_11
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Basic
/-! Source Exercise17.27 (canonical17.9.17). The fixed primes and concrete
primitive generators remove the conjectural prime search of Exercise17.25.
Inputs/outputs are packed base-2^k arrays, not free large integer words. -/
@[expose] public section
noncomputable section
open Polynomial
namespace ANTLocal.Ch17.ConcreteFFT

def p64 : ℕ := 2^59*27+1
def p1 : ℕ := 2^30*3+1
def p2 : ℕ := 2^28*13+1
def p3 : ℕ := 2^27*29+1
def modulusProduct : ℕ := p1*p2*p3

def chunks (k ell : ℕ) : ℕ := (ell+k-1)/k
def level (k ell : ℕ) : ℕ := Nat.clog 2 (2*chunks k ell)
def digit (k a i : ℕ) : ℕ := a/2^(k*i)%2^k

def digitPolynomial (k ell a : ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range (chunks k ell), monomial i (digit k a i)
def coefficient (k ell a b i : ℕ) : ℕ :=
  (digitPolynomial k ell a * digitPolynomial k ell b).coeff i

def root (p generator k ell : ℕ) : ZMod p :=
  (generator : ZMod p)^((p-1)/2^level k ell)
def padded (p k ell a : ℕ) (i : Fin (2^level k ell)) : ZMod p :=
  if i.val < chunks k ell then (digit k a i.val : ZMod p) else 0

/-- Inverse DFT of the pointwise product of the two forward DFTs. -/
def fftCoefficient (p generator k ell a b : ℕ) (i : Fin (2^level k ell)) : ZMod p :=
  (2^level k ell : ZMod p)⁻¹ *
    FFT.dft (level k ell) (root p generator k ell)⁻¹
      (fun j => FFT.dft (level k ell) (root p generator k ell) (padded p k ell a) j *
        FFT.dft (level k ell) (root p generator k ell) (padded p k ell b) j) i

def invMod (a p : ℕ) : ℕ := ((a : ZMod p)⁻¹).val
/-- Canonical CRT lift in [0,p1*p2*p3); all arithmetic is explicit. -/
def crtLift (r1 r2 r3 : ℕ) : ℕ :=
  (r1*(p2*p3)*invMod (p2*p3) p1 +
   r2*(p1*p3)*invMod (p1*p3) p2 +
   r3*(p1*p2)*invMod (p1*p2) p3) % modulusProduct

def recovered64 (ell a b i : ℕ) : ℕ :=
  (fftCoefficient p64 5 20 ell a b ⟨i % 2^level 20 ell, Nat.mod_lt _ (by positivity)⟩).val

def recovered32 (ell a b i : ℕ) : ℕ :=
  crtLift
    (fftCoefficient p1 5 32 ell a b ⟨i % 2^level 32 ell, Nat.mod_lt _ (by positivity)⟩).val
    (fftCoefficient p2 3 32 ell a b ⟨i % 2^level 32 ell, Nat.mod_lt _ (by positivity)⟩).val
    (fftCoefficient p3 3 32 ell a b ⟨i % 2^level 32 ell, Nat.mod_lt _ (by positivity)⟩).val

def assemble (k ell : ℕ) (c : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2*chunks k ell-1), c i * (2^k)^i

def packedInput (k ell a b : ℕ) : List ℤ :=
  [(ell:ℤ), (chunks k ell:ℤ)] ++
    (List.ofFn (fun i : Fin (chunks k ell) => (digit k a i.val : ℤ))) ++
    (List.ofFn (fun i : Fin (chunks k ell) => (digit k b i.val : ℤ)))

/-- Stronger than the generic polynomial store bound: every stored integer is
an unsigned word of the advertised width throughout an actual halting run. -/
def WordOperand (bits : ℕ) : IntRAM.Operand → Prop
  | .constant z => 0 ≤ z ∧ z < (2^bits : ℕ)
  | .direct a => a < 2^bits
  | .indirect a => a < 2^bits

def WordDestination (bits : ℕ) : IntRAM.Destination → Prop
  | .direct a => a < 2^bits
  | .indirect a => a < 2^bits

def WordInstruction (bits : ℕ) : IntRAM.Instruction → Prop
  | .halt => True
  | .arithmetic _ a b c => WordOperand bits a ∧ WordOperand bits b ∧ WordDestination bits c
  | .branch _ a b target => WordOperand bits a ∧ WordOperand bits b ∧ target < 2^bits

def WordProgram (bits : ℕ) (code : IntRAM.Program) : Prop :=
  code.length < 2^bits ∧ ∀ instruction ∈ code, WordInstruction bits instruction

def WordRawWithin (code : IntRAM.Program) (input output : List ℤ)
    (bound : ℝ) (bits : ℕ) : Prop :=
  WordProgram bits code ∧ ∃ time C d : ℕ, (time : ℝ) ≤ bound ∧ IntRAM.ExecutesRaw code input output time C d ∧
    ∀ elapsed : ℕ, elapsed < time → ∀ state : IntRAM.State,
      IntRAM.run code ⟨0, fun i => input.getD i 0⟩ elapsed = some state →
      ∀ cell : ℕ, 0 ≤ state.memory cell ∧ state.memory cell < (2^bits : ℕ)

/-- Numerical primes, their exact word widths, and explicit primitive generators. -/
theorem fixed_prime_and_generator_data :
    p64.Prime ∧ 2^63 ≤ p64 ∧ p64 < 2^64 ∧
      IsPrimitiveRoot (5 : ZMod p64) (p64-1) ∧
    p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      (∀ p ∈ [p1,p2,p3], 2^31 ≤ p ∧ p < 2^32) ∧
      IsPrimitiveRoot (5 : ZMod p1) (p1-1) ∧
      IsPrimitiveRoot (3 : ZMod p2) (p2-1) ∧
      IsPrimitiveRoot (3 : ZMod p3) (p3-1) ∧
      p1.Coprime p2 ∧ p1.Coprime p3 ∧ p2.Coprime p3 := by sorry

/-- Part(a): no coefficient wraps modulo the 64-bit prime; the FFT level fits
its available 2^59-th roots for every specified input length. -/
theorem sixty_four_bit_fft (ell a b : ℕ) (hl : 1 ≤ ell) (hu : ell ≤ 2^27)
    (ha : Nat.size a ≤ ell) (hb : Nat.size b ≤ ell) :
    2*chunks 20 ell ≤ 2^level 20 ell ∧
    2^level 20 ell < 4*chunks 20 ell ∧ level 20 ell ≤ 24 ∧
    2^40*chunks 20 ell < p64 ∧
    IsPrimitiveRoot (root p64 5 20 ell) (2^level 20 ell) ∧
    (∀ i < 2*chunks 20 ell-1,
      coefficient 20 ell a b i < p64 ∧ recovered64 ell a b i = coefficient 20 ell a b i) ∧
    assemble 20 ell (recovered64 ell a b) = a*b := by sorry

/-- Part(b): the common transform length divides ALL three p_i-1, and the
integer coefficient bound is below the PRODUCT, not below each individual p_i. -/
theorem thirty_two_bit_crt_fft (ell a b : ℕ) (hl : 1 ≤ ell) (hu : ell ≤ 2^31)
    (ha : Nat.size a ≤ ell) (hb : Nat.size b ≤ ell) :
    2*chunks 32 ell ≤ 2^level 32 ell ∧
    2^level 32 ell < 4*chunks 32 ell ∧ level 32 ell ≤ 27 ∧
    2^64*chunks 32 ell < modulusProduct ∧
    IsPrimitiveRoot (root p1 5 32 ell) (2^level 32 ell) ∧
    IsPrimitiveRoot (root p2 3 32 ell) (2^level 32 ell) ∧
    IsPrimitiveRoot (root p3 3 32 ell) (2^level 32 ell) ∧
    (∀ i < 2*chunks 32 ell-1,
      coefficient 32 ell a b i < modulusProduct ∧
      recovered32 ell a b i = coefficient 32 ell a b i) ∧
    assemble 32 ell (recovered32 ell a b) = a*b := by sorry

/-- The hardware motivation is exact: residue products are double words and
their quotient and remainder modulo p_i are again single words. -/
theorem residue_double_word_bounds (p : ℕ) (hp : p ∈ [p1,p2,p3])
    (x y : ℕ) (hx : x < p) (hy : y < p) :
    x*y < 2^64 ∧ x*y/p < 2^32 ∧ x*y%p < 2^32 := by sorry

/-- Packed-word implementations charge all real RAM instructions, including
carry propagation and the fixed-width multi-limb CRT. No input coefficient,
prime, root, CRT lift, or product is supplied by an oracle. -/
theorem concrete_word_ram_programs :
    ∃ code64 code32 : IntRAM.Program, ∃ A : ℝ, 0 < A ∧
      (∀ ell a b : ℕ, 1 ≤ ell → ell ≤ 2^27 → Nat.size a ≤ ell → Nat.size b ≤ ell →
        WordRawWithin code64 (packedInput 20 ell a b) (IntRAM.radixVector (2^20) (a*b))
          (A*(chunks 20 ell:ℝ)*(level 20 ell+1)) 64) ∧
      (∀ ell a b : ℕ, 1 ≤ ell → ell ≤ 2^31 → Nat.size a ≤ ell → Nat.size b ≤ ell →
        WordRawWithin code32 (packedInput 32 ell a b) (IntRAM.radixVector (2^32) (a*b))
          (A*(chunks 32 ell:ℝ)*(level 32 ell+1)) 32) := by sorry
end ANTLocal.Ch17.ConcreteFFT
end
