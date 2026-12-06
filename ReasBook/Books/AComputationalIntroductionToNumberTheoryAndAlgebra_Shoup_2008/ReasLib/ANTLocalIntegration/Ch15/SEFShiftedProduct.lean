/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicCoefficient
import Mathlib.Tactic

/-! Reuse the bounded coefficient multiply and reduction for two ordinary
residues. Clear the accumulator on every call, so repeated relation
attempts may reuse dirty scratch buffers. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM CRT.BinaryMerge
open AKS.IntProgram.Cyclic

def clearOut := stagedTransfer ⟨182,182,186⟩ true
def multiplyMod := seq clearOut coefficientUpdate

def productTicks (w : ℕ) := 4+6*(2*w)+coefficientTicks w

theorem multiplyMod_run (P : Program) (pc q b o u v w L stop B x y n : ℕ) (m : Memory)
    (loc : Occurs P pc multiplyMod) (geom : CoefficientLayout q b o u v w L stop B)
    (ports : CoefficientControls m q b o u v w)
    (qx : q+w ≤ o ∨ o+2*w ≤ q) (bx : b+2*w ≤ o ∨ o+2*w ≤ b)
    (vx : v+w ≤ o ∨ o+2*w ≤ v)
    (a : NaturalWord m q w x) (bword : NaturalWord m b (2*w) y) (modulus : NaturalWord m v w n)
    (positive : 0<n) (space : 2*n ≤ 2^w) (xsmall : x<n) (ysmall : y<n)
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+146,z⟩ (productTicks w) B ∧
      NaturalWord z o (2*w) (x*y%n) ∧ BinaryHeap stop z ∧
      ∀ i, 128 ≤ i → (i<o ∨ o+2*w ≤ i) → (i<u ∨ u+2*w ≤ i) → z i=m i := by
  obtain ⟨clear,multiply⟩ := occurs_seq (a:=clearOut) loc rfl
  have top := geom.remainderFits.1
  have room := geom.multiply.addendRoom
  obtain ⟨v0,prep,zero,frame⟩ := stagedTransfer_run P pc o o (2*w) B ⟨182,182,186⟩ m true clear
    (by decide) (by decide) (by decide) ports.oReg ports.oReg ports.uReg top top room room (.inl le_rfl) safe
  have zword : NaturalWord v0 o (2*w) 0 := NaturalWord.zero (by simpa using zero)
  have low (i : ℕ) (hi : 128 ≤ i) (small : i<259) : v0 i=m i := frame _ hi (.inl (by omega))
  have p : CoefficientControls v0 q b o u v w := by
    constructor
    all_goals apply (low _ (by decide) (by decide)).trans
    all_goals first | exact ports.qReg | exact ports.bReg | exact ports.oReg | exact ports.tReg | exact ports.dReg |
      exact ports.wReg | exact ports.uReg | exact ports.zeroReg | exact ports.oneReg | exact ports.seedReg
  have qa := geom.multiply.qBig
  have ba := geom.multiply.curBig
  have ma := geom.divisorFits.1
  have aa : NaturalWord v0 q w x := a.transport fun i hi => frame _ (by omega) (by omega)
  have bb : NaturalWord v0 b (2*w) y := bword.transport fun i hi => frame _ (by omega) (by omega)
  have nn : NaturalWord v0 v w n := modulus.transport fun i hi => frame _ (by omega) (by omega)
  obtain ⟨z,path,ret,heap2,keep⟩ := coefficient_update_run P (pc+9) q b o u v w L stop B v0 x y 0 n
    multiply geom p aa bb zword nn positive space xsmall ysmall positive (heap_after_naturalWord heap zword frame)
    (boundedPath_final prep)
  exact ⟨z,boundedPath_trans prep path,by simpa using ret,heap2,
    fun i hi away other => (keep _ hi (by omega) other).trans (frame _ hi away)⟩

def inputQ (square : Bool) := if square then 190 else 192
def inputB (square : Bool) := if square then 190 else 191
def outputO (square : Bool) := if square then 192 else 193

def moves (square : Bool) : List (ℕ×ℕ) :=
  [(180,inputQ square),(181,inputB square),(182,outputO square),(183,194),(184,195),(185,196),(186,197)]

def call (square : Bool) := seq (controlTape (copyWrites (moves square))) multiplyMod
def bank (w i : ℕ) := 259+2*i*w
abbrev lenv (w : ℕ) := 6*w
abbrev binaryStop (w : ℕ) := 265+30*w

structure Ports (m : Memory) (w : ℕ) : Prop where
  bankPtr : ∀ i, i<6 → m (190+i)=(bank w i:ℤ)
  width : m 196=(w:ℤ)
  wide : m 197=((2*w:ℕ):ℤ)
  zero : m regZero=0
  one : m regOne=1
  seed : m regSeed=260

def sourceQ (square : Bool) := if square then 0 else 2
def sourceB (square : Bool) := if square then 0 else 1
def destO (square : Bool) := if square then 2 else 3

theorem call_run (P : Program) (pc w B x y n : ℕ) (m : Memory) (sq : Bool)
    (loc : Occurs P pc (call sq)) (physical : Ports m w)
    (a : NaturalWord m (bank w (sourceQ sq)) w x)
    (b : NaturalWord m (bank w (sourceB sq)) (2*w) y) (modulus : NaturalWord m (bank w 5) w n)
    (pos : 0<n) (width : 0<w) (space : 2*n ≤ 2^w) (smallX : x<n) (smallY : y<n)
    (heap : BinaryHeap (binaryStop w) m) (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+153,z⟩ (7+productTicks w) B ∧
      NaturalWord z (bank w (destO sq)) (2*w) (x*y%n) ∧ BinaryHeap (binaryStop w) z ∧
      Ports z w ∧
      ∀ i, 187 ≤ i → (i<bank w (destO sq) ∨ bank w (destO sq)+2*w ≤ i) →
        (i<bank w 4 ∨ bank w 4+2*w ≤ i) → z i=m i := by
  classical
  have locs := occurs_seq (a:=controlTape (copyWrites (moves sq))) loc rfl
  let prep := snapshotMemory m (moves sq) m
  have shape (p : ℕ×ℕ) (h : p∈moves sq) : p.1 < 187 ∧ 187 ≤ p.2 := by
    cases sq <;> simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at h <;>
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨first,unchanged⟩ := snapshotCopies_run P pc 187 B (moves sq) m locs.1 shape safe
  have high (i : ℕ) (hi : 187 ≤ i) : prep i=m i := by
    apply unchanged
    simp [moves]
    omega
  have ports : CoefficientControls prep (bank w (sourceQ sq)) (bank w (sourceB sq))
      (bank w (destO sq)) (bank w 4) (bank w 5) w := by
    cases sq <;> constructor
    all_goals first
      | exact (high _ (by decide)).trans physical.zero
      | exact (high _ (by decide)).trans physical.one
      | exact (high _ (by decide)).trans physical.seed
      | simpa [prep,snapshotMemory,moves,inputQ,inputB,outputO,sourceQ,sourceB,destO] using physical.width
      | simpa [prep,snapshotMemory,moves,inputQ,inputB,outputO,sourceQ,sourceB,destO] using physical.wide
      | first
        | simpa [prep,snapshotMemory,moves,inputQ,inputB,outputO,sourceQ,sourceB,destO] using physical.bankPtr 0 (by decide)
        | simpa [prep,snapshotMemory,moves,inputQ,inputB,outputO,sourceQ,sourceB,destO] using physical.bankPtr 1 (by decide)
        | simpa [prep,snapshotMemory,moves,inputQ,inputB,outputO,sourceQ,sourceB,destO] using physical.bankPtr 2 (by decide)
        | simpa [prep,snapshotMemory,moves,inputQ,inputB,outputO,sourceQ,sourceB,destO] using physical.bankPtr 3 (by decide)
        | simpa [prep,snapshotMemory,moves,inputQ,inputB,outputO,sourceQ,sourceB,destO] using physical.bankPtr 4 (by decide)
        | simpa [prep,snapshotMemory,moves,inputQ,inputB,outputO,sourceQ,sourceB,destO] using physical.bankPtr 5 (by decide)
  have geo : CoefficientLayout (bank w (sourceQ sq)) (bank w (sourceB sq)) (bank w (destO sq)) (bank w 4) (bank w 5)
      w (lenv w) (binaryStop w) B := by
    cases sq <;> refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      (try simp [bank,sourceQ,sourceB,destO,lenv,binaryStop] at *); all_goals omega
  have bx (i j : ℕ) : 259 ≤ bank w i+j := by dsimp [bank];omega
  have he : BinaryHeap (binaryStop w) prep := fun i hi top => by rw [high _ (by omega)];exact heap _ hi top
  obtain ⟨z,path,v,hz,fr⟩ := multiplyMod_run P (pc+7) _ _ _ _ _ w (lenv w) (binaryStop w) B x y n prep
    locs.2 geo ports (by cases sq <;> simp [bank,sourceQ,destO] <;> omega)
    (by cases sq <;> simp [bank,sourceB,destO] <;> omega)
    (by cases sq <;> simp [bank,destO] <;> omega)
    (a.transport fun i hi => high _ (by have := bx (sourceQ sq) i;omega))
    (b.transport fun i hi => high _ (by have := bx (sourceB sq) i;omega))
    (modulus.transport fun i hi => high _ (by have := bx 5 i;omega)) pos space smallX smallY he (boundedPath_final first)
  have stable (i : ℕ) (hi : 187 ≤ i) (o : i<bank w (destO sq) ∨ bank w (destO sq)+2*w ≤ i)
      (u : i<bank w 4 ∨ bank w 4+2*w ≤ i) : z i=m i := (fr i (by omega) o u).trans (high i hi)
  have regs (i : ℕ) (lo : 187 ≤ i) (up : i<259) : z i=m i := stable i lo (.inl (by dsimp [bank];omega)) (.inl (by dsimp [bank];omega))
  exact ⟨z,boundedPath_trans first path,v,hz,
    ⟨fun i hi => (regs _ (by omega) (by omega)).trans (physical.bankPtr i hi),(regs _ (by decide) (by decide)).trans physical.width,
      (regs _ (by decide) (by decide)).trans physical.wide,(regs _ (by decide) (by decide)).trans physical.zero,
      (regs _ (by decide) (by decide)).trans physical.one,(regs _ (by decide) (by decide)).trans physical.seed⟩,stable⟩

end ANTLocal.Ch15.SEFProduct
