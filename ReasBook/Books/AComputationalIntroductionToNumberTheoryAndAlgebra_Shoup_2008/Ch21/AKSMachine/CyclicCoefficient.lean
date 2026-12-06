/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
import Mathlib.Tactic

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM

/-- Addresses of the two input coefficients, output coefficient, multiplication
scratch, and modulus. All coefficient banks store little-endian binary digits. -/
def coefficientMultiplyPorts : CRT.BinaryMerge.MultiplyPorts :=
  ⟨180, 181, 183, 182, 185, 186⟩

def coefficientReducePorts : ReduceRegisters :=
  ⟨182, 184, 183, 185, 186⟩

def coefficientUpdate : Block :=
  seq (CRT.BinaryMerge.configuredMultiplyAdd coefficientMultiplyPorts)
      (reduce coefficientReducePorts)

def coefficientTicks (w : ℕ) : ℕ :=
  (18 + 20*(2*w) + w*(12+23*(2*w))) + (15+6*w+(2*w)*(20+32*w))

structure CoefficientLayout (q base out tmp modulus w Lenv stop B : ℕ) : Prop where
  multiply : CRT.BinaryMerge.MulAddGeometry q base tmp out w (2*w) B
  remainderFits : 259 ≤ out ∧ out ≤ 259+2*Lenv
  divisorFits : 259 ≤ modulus ∧ modulus ≤ 259+2*Lenv
  numeratorFits : 259 ≤ tmp ∧ tmp ≤ 259+2*Lenv
  scan : ANT.Ch4.AdaptiveDivision.ScanBanks out modulus tmp w (2*w)
  divisorSeparate : modulus+w ≤ tmp ∨ tmp+2*w ≤ modulus
  positive : 1 ≤ w
  lengthFits : 2*w ≤ Lenv+1
  heapFits : 264+5*Lenv < stop
  boundFits : 264+5*Lenv ≤ B

structure CoefficientControls (m : Memory) (q base out tmp modulus w : ℕ) : Prop where
  qReg : m 180 = (q:ℤ)
  bReg : m 181 = (base:ℤ)
  oReg : m 182 = (out:ℤ)
  tReg : m 183 = (tmp:ℤ)
  dReg : m 184 = (modulus:ℤ)
  wReg : m 185 = (w:ℤ)
  uReg : m 186 = ((2*w:ℕ):ℤ)
  zeroReg : m regZero = 0
  oneReg : m regOne = 1
  seedReg : m regSeed = 260

theorem coefficient_ticks_bound (w : ℕ) (hw : 1 ≤ w) :
    coefficientTicks w ≤ 241*w^2 := by
  unfold coefficientTicks
  have step : w ≤ w*w := by
    simpa using Nat.mul_le_mul_left w hw
  nlinarith

set_option maxHeartbeats 1200000 in
theorem coefficient_update_run (P : Program) (pc q base out tmp modulus w Lenv stop B : ℕ)
    (m : Memory) (x y c n : ℕ) (loc : Occurs P pc coefficientUpdate)
    (layout : CoefficientLayout q base out tmp modulus w Lenv stop B)
    (ports : CoefficientControls m q base out tmp modulus w)
    (xm : NaturalWord m q w x) (ym : NaturalWord m base (2*w) y)
    (cm : NaturalWord m out (2*w) c) (nm : NaturalWord m modulus w n)
    (nPos : 0 < n) (nFit : 2*n ≤ 2^w)
    (hx : x < n) (hy : y < n) (hc : c < n)
    (heap : BinaryHeap stop m) (bound : StoreBound B m) :
    ∃ final, BoundedPath P ⟨pc,m⟩ ⟨pc+137,final⟩ (coefficientTicks w) B ∧
      NaturalWord final out (2*w) ((c+x*y)%n) ∧ BinaryHeap stop final ∧
      ∀ i, 128 ≤ i → (i < out ∨ out + w ≤ i) → (i < tmp ∨ tmp + 2*w ≤ i) → final i=m i := by
  obtain ⟨mulAt, modAt⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq
    (a:=CRT.BinaryMerge.configuredMultiplyAdd coefficientMultiplyPorts)
    (b:=reduce coefficientReducePorts) loc rfl
  have sumFit : c+x*y < 2^(2*w) := by
    have nx : x+1 ≤ n := by omega
    have ny : y+1 ≤ n := by omega
    have nmul := Nat.mul_le_mul nx ny
    have npow : n*n ≤ 2^w*2^w := Nat.mul_le_mul (by omega) (by omega)
    rw [two_mul,pow_add]
    nlinarith
  have mulPorts : coefficientMultiplyPorts.High := by constructor <;> decide
  obtain ⟨mid, mult, prod, mframe⟩ :=
    CRT.BinaryMerge.configuredMultiplyAdd_run P pc q base tmp out w (2*w) x y c B m
      coefficientMultiplyPorts mulAt mulPorts (by decide) layout.multiply
      ports.qReg (ym.as_inverseWord ports.bReg) ports.tReg (cm.as_inverseWord ports.oReg)
      ports.uReg ports.wReg xm.digits xm.fits sumFit bound
  have tmpLow : 259 ≤ tmp := layout.numeratorFits.1
  have save (i : ℕ) (lo : 128 ≤ i) (hi : i < 259) : mid i=m i :=
    mframe i lo (Or.inl (by omega))
  have modulus2 : NaturalWord mid modulus w n :=
    nm.high_framed (by have := layout.divisorFits.1; omega) layout.divisorSeparate mframe
  have midProduct : NaturalWord mid tmp (2*w) (c+x*y) := NaturalWord.of_inverseWord prod
  have midHeap := heap_after_naturalWord heap midProduct mframe
  have modPorts : coefficientReducePorts.Stable := by
    constructor <;> norm_num [StablePort,coefficientReducePorts]
  have widthFit : w ≤ Lenv+1 := by have := layout.lengthFits; omega
  have doubleFit : 2*(n:ℤ) ≤ 2^w := by exact_mod_cast nFit
  obtain ⟨final, div, reduced, heap2, dframe⟩ :=
    reduce_run P (pc+68) out modulus tmp w (2*w) (c+x*y) n Lenv stop B coefficientReducePorts mid
      modAt modPorts
      ((save 182 (by decide) (by decide)).trans ports.oReg)
      ((save 184 (by decide) (by decide)).trans ports.dReg)
      ((save 183 (by decide) (by decide)).trans ports.tReg)
      ((save 185 (by decide) (by decide)).trans ports.wReg)
      ((save 186 (by decide) (by decide)).trans ports.uReg)
      ((save regZero (by decide) (by decide)).trans ports.zeroReg)
      ((save regOne (by decide) (by decide)).trans ports.oneReg)
      ((save regSeed (by decide) (by decide)).trans ports.seedReg)
      layout.remainderFits layout.divisorFits layout.numeratorFits
      layout.scan midProduct modulus2 nPos doubleFit ⟨layout.positive,widthFit⟩ layout.lengthFits
      layout.heapFits layout.boundFits midHeap (boundedPath_final mult)
  have original (i : ℕ) (hi : 128 ≤ i) (hout : i < out ∨ out + w ≤ i)
      (htmp : i < tmp ∨ tmp + 2*w ≤ i) : final i=m i :=
    (dframe i hi hout).trans (mframe i hi htmp)
  refine ⟨final, by simpa [coefficientTicks,Nat.add_assoc] using boundedPath_trans mult div,
    reduced.pad (by omega) ?_, heap2, original⟩
  intro i lo hi
  have sep := layout.multiply.addendSeparate
  rw [original (out+i) (by have := layout.remainderFits.1; omega) (by omega) (by omega),
    cm.digits i hi, high_bit_zero (hc.trans nm.fits) lo]
