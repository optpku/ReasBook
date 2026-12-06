/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicCoefficient

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM CRT.BinaryInverse

def coefficientAddress (base w : ℕ) {r : ℕ} (i : Fin r) : ℕ := base + (i:ℕ)*(2*w)

def vectorCells (r w : ℕ) : ℕ := r*(2*w)

def VectorWord (m : Memory) (base w : ℕ) {r : ℕ} (v : Fin r → ℕ) : Prop :=
  ∀ i, NaturalWord m (coefficientAddress base w i) (2*w) (v i)

theorem coefficient_below {r : ℕ} (base w : ℕ) (i : Fin r) :
    base ≤ coefficientAddress base w i ∧ coefficientAddress base w i + 2*w ≤ base + vectorCells r w := by
  have row := Nat.mul_le_mul_right (2*w) (show i.val+1 ≤ r by have := i.isLt; omega)
  unfold coefficientAddress vectorCells
  rw [Nat.add_mul,one_mul] at row
  omega

theorem coefficient_disjoint {r : ℕ} (base w : ℕ) (i j : Fin r) (hne : i≠j) :
    coefficientAddress base w i+2*w ≤ coefficientAddress base w j ∨
      coefficientAddress base w j+2*w ≤ coefficientAddress base w i := by
  unfold coefficientAddress
  have neq : i.val≠j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne neq with less|great
  · have row := Nat.mul_le_mul_right (2*w) (show i.val+1 ≤ j.val by omega)
    rw [Nat.add_mul,one_mul] at row
    exact Or.inl (by omega)
  · have row := Nat.mul_le_mul_right (2*w) (show j.val+1 ≤ i.val by omega)
    rw [Nat.add_mul,one_mul] at row
    exact Or.inr (by omega)

def clearVector (baseRegister : ℕ) : Block :=
  stagedMove true (fromReg baseRegister) (fromReg baseRegister) (fromReg 194)

def copyVector (sourceRegister destRegister : ℕ) : Block :=
  stagedMove false (fromReg sourceRegister) (fromReg destRegister) (fromReg 194)

def vectorMoveTicks (r w : ℕ) : ℕ := 4 + 6*vectorCells r w

private theorem high_move_heap {m out : Memory} {src dst size stop : ℕ} {clear : Bool}
    (part : MoveFrame m out src dst size clear)
    (srcHi : 259 ≤ src) (srcEnd : src+size ≤ stop) (heap : BinaryHeap stop m) :
    BinaryHeap stop out := by
  intro i hi cap
  by_cases inside : dst ≤ i ∧ i < dst+size
  · have here : i=dst+(i-dst) := by omega
    rw [here,part.data (i-dst) (by omega)]
    cases clear
    · simp only [Bool.false_eq_true,ite_false]
      exact heap _ (by omega) (by omega)
    · simp
  · rw [part.frame i (by change i≠121;omega) (by change i≠122;omega) (by change i≠123;omega)
      (by omega)]
    exact heap i hi cap

theorem clear_vector_run {P : Program} {pc r w a aReg stop B : ℕ} {m : Memory}
    (loc : Occurs P pc (clearVector aReg))
    (aRead : m aReg=(a:ℤ)) (spanRead : m 194=(vectorCells r w:ℤ)) (aRegNo : aReg≠121)
    (base : 259 ≤ a) (stopRoom : a+vectorCells r w ≤ stop) (room : a+vectorCells r w ≤ B)
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+9,out⟩ (vectorMoveTicks r w) B ∧
      VectorWord out a w (fun _ : Fin r => 0) ∧ BinaryHeap stop out ∧
      MoveFrame m out a a (vectorCells r w) true := by
  obtain ⟨out,run,frame⟩ := stagedMove_run P pc a a (vectorCells r w) B m true
    (fromReg aReg) (fromReg aReg) (fromReg 194) loc
    (by simpa [fromReg,ANTLocal.IntRAM.read] using aRead)
    (by simpa [fromReg,ANTLocal.IntRAM.read,show aReg≠CRT.BitRAM.cpFrom from aRegNo] using aRead)
    (by simpa [fromReg,ANTLocal.IntRAM.read,CRT.BitRAM.cpFrom,CRT.BitRAM.cpTo] using spanRead)
    (Or.inr (by omega)) (Or.inr (by omega)) room room (Or.inl le_rfl) safe
  refine ⟨out,run,?_,high_move_heap frame base stopRoom heap,frame⟩
  intro i
  have fit := (coefficient_below a w i).2
  apply NaturalWord.zero
  intro j hj
  have addr : coefficientAddress a w i+j = a+(i.val*(2*w)+j) := by simp [coefficientAddress,Nat.add_assoc]
  rw [addr,frame.data]
  · rfl
  · unfold coefficientAddress at fit
    omega

theorem copy_vector_run {P : Program} {pc r w a b aReg bReg stop B : ℕ} {m : Memory}
    {v : Fin r → ℕ} (loc : Occurs P pc (copyVector aReg bReg))
    (aRead : m aReg=(a:ℤ)) (bRead : m bReg=(b:ℤ)) (spanRead : m 194=(vectorCells r w:ℤ))
    (bRegNo : bReg≠121) (aBase : 259 ≤ a) (bBase : 259 ≤ b)
    (stopRoom : a+vectorCells r w ≤ stop) (aRoom : a+vectorCells r w ≤ B) (bRoom : b+vectorCells r w ≤ B)
    (apart : b ≤ a ∨ a+vectorCells r w ≤ b)
    (hWords : VectorWord m a w v) (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+9,out⟩ (vectorMoveTicks r w) B ∧
      VectorWord out b w v ∧ BinaryHeap stop out ∧ MoveFrame m out a b (vectorCells r w) false := by
  obtain ⟨out,run,frame⟩ := stagedMove_run P pc a b (vectorCells r w) B m false
    (fromReg aReg) (fromReg bReg) (fromReg 194) loc
    (by simpa [fromReg,ANTLocal.IntRAM.read] using aRead)
    (by simpa [fromReg,ANTLocal.IntRAM.read,show bReg≠CRT.BitRAM.cpFrom from bRegNo] using bRead)
    (by simpa [fromReg,ANTLocal.IntRAM.read,CRT.BitRAM.cpFrom,CRT.BitRAM.cpTo] using spanRead)
    (Or.inr (by omega)) (Or.inr (by omega)) aRoom bRoom apart safe
  refine ⟨out,run,?_,high_move_heap frame aBase stopRoom heap,frame⟩
  intro i
  have fit := (coefficient_below a w i).2
  apply (hWords i).transport
  intro j hj
  have addr : coefficientAddress b w i+j = b+(i.val*(2*w)+j) := by simp [coefficientAddress,Nat.add_assoc]
  rw [addr,frame.data]
  · simp [coefficientAddress,Nat.add_assoc]
  · unfold coefficientAddress at fit
    omega

end AKS.IntProgram.Cyclic
