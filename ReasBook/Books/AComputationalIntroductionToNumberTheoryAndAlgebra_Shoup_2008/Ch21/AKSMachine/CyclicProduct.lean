/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicMultiply

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM
open CRT.BinaryMerge (ControlWrite ControlTrace controlTape controlTape_run)

def productWrites (left right output : ℕ) : List ControlWrite :=
  [ControlWrite.copy 190 left,ControlWrite.copy 191 right,ControlWrite.copy 192 output]

def productBlock (left right output : ℕ) : Block :=
  seq (controlTape (productWrites left right output)) (seq (clearVector 192) convolutionCore)

def productTicks (r w : ℕ) : ℕ := 3 + vectorMoveTicks r w + convolutionTicks r w

def productChanges (p : ℕ) : Prop := multiplyChanges p ∨ 190 ≤ p ∧ p ≤ 192

def productFrame (m out : Memory) (output r w tmp : ℕ) : Prop :=
  ∀ p, 128 ≤ p → ¬productChanges p → (p < output ∨ output+vectorCells r w ≤ p) →
    (p < tmp ∨ tmp+2*w ≤ p) → out p=m p

structure ProductControls (m : Memory) (n r tmp modulus w : ℕ) : Prop where
  count : m 189=(r:ℤ)
  temporary : m 183=(tmp:ℤ)
  divisor : m 184=(modulus:ℤ)
  width : m 185=(w:ℤ)
  stride : m 186=(2*w:ℤ)
  span : m 194=(vectorCells r w:ℤ)
  divisorWord : NaturalWord m modulus w n
  zero : m regZero=0
  one : m regOne=1
  seed : m regSeed=260

set_option maxHeartbeats 1800000 in
theorem product_run {P : Program} {pc n r left right output tmp modulus w Lenv stop B : ℕ}
    {m : Memory} {rPos : 0 < r} {a b : Fin r → ℕ}
    (ar br cr : ℕ) (loc : Occurs P pc (productBlock ar br cr))
    (aRead : m ar=(left:ℤ)) (bRead : m br=(right:ℤ)) (cRead : m cr=(output:ℤ))
    (regs : ∀ p ∈ [ar,br,cr], p < 190 ∨ 192 < p)
    (layout : CyclicMultiplyLayout r left right output tmp modulus w Lenv stop B rPos)
    (controls : ProductControls m n r tmp modulus w)
    (aWords : VectorWord m left w a) (bWords : VectorWord m right w b)
    (nPos : 0 < n) (nFit : 2*n ≤ 2^w) (aRed : ∀ i, a i < n) (bRed : ∀ i, b i < n)
    (outRoom : output+vectorCells r w ≤ B) (outStop : output+vectorCells r w ≤ stop)
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ final v, BoundedPath P ⟨pc,m⟩ ⟨pc+167,final⟩ (productTicks r w) B ∧
      VectorWord final output w v ∧ (∀ i,v i < n) ∧
      interpret (n:=n) v=interpret (n:=n) a*interpret (n:=n) b ∧
      BinaryHeap stop final ∧ productFrame m final output r w tmp := by
  let zero : Fin r := ⟨0,rPos⟩
  have l0 := layout.fits zero zero
  have aPos : 259 ≤ left := by simpa [zero,coefficientAddress] using l0.multiply.qBig
  have bPos : 259 ≤ right := by simpa [zero,coefficientAddress] using l0.multiply.curBig
  have cPos : 259 ≤ output := by simpa [zero,coefficientAddress,shift] using l0.remainderFits.1
  have dPos : 259 ≤ modulus := l0.divisorFits.1
  let t0 := Function.update m 190 (m ar)
  let t1 := Function.update t0 191 (t0 br)
  let t2 := Function.update t1 192 (t1 cr)
  have hl := regs ar (by simp)
  have hr := regs br (by simp)
  have hc := regs cr (by simp)
  have t0Bound : StoreBound B t0 := boundedUpdate safe (safe ar)
  have t1Bound : StoreBound B t1 := boundedUpdate t0Bound (t0Bound br)
  have trace : ControlTrace B (productWrites ar br cr) m t2 :=
    .copy (safe ar) (.copy (t0Bound br) (.copy (t1Bound cr) (.empty t2)))
  obtain ⟨here,tail⟩ := occurs_seq
    (a:=controlTape (productWrites ar br cr)) (b:=seq (clearVector 192) convolutionCore) loc rfl
  obtain ⟨clearAt,convAt⟩ := occurs_seq (a:=clearVector 192) (b:=convolutionCore) tail rfl
  have init : BoundedPath P ⟨pc,m⟩ ⟨pc+3,t2⟩ 3 B :=
    controlTape_run P pc B _ m t2 here trace safe
  have tframe (p : ℕ) (hp : p < 190 ∨ 192 < p) : t2 p=m p := by
    simp only [t2,t1,t0,Function.update_of_ne (by omega : p≠192),
      Function.update_of_ne (by omega : p≠191),Function.update_of_ne (by omega : p≠190)]
  have ready190 : t2 190=(left:ℤ) := by simp [t2,t1,t0,aRead]
  have ready191 : t2 191=(right:ℤ) := by
    simp [t2,t1,t0,Function.update_of_ne (by omega : br≠190),bRead]
  have ready192 : t2 192=(output:ℤ) := by
    simp [t2,t1,t0,Function.update_of_ne (by omega : cr≠191),
      Function.update_of_ne (by omega : cr≠190),cRead]
  have heap2 : BinaryHeap stop t2 := by
    intro p lo hi
    rw [tframe p (Or.inr (by omega))]
    exact heap p lo hi
  have span2 : t2 194=(vectorCells r w:ℤ) := (tframe 194 (by decide)).trans controls.span
  obtain ⟨clean,cleared,clearWords,heap3,clearFrame⟩ :=
    clear_vector_run clearAt ready192 span2 (by decide) cPos outStop outRoom heap2 (boundedPath_final init)
  have cleanFrame (p : ℕ) (lo : 128 ≤ p) (outside : p < output ∨ output+vectorCells r w ≤ p) :
      clean p=t2 p :=
    clearFrame.frame p (by change p≠121;omega) (by change p≠122;omega)
      (by change p≠123;omega) outside
  have vecFrame (p : ℕ) (lo : 259 ≤ p) (outside : p < output ∨ output+vectorCells r w ≤ p) :
      clean p=m p := (cleanFrame p (by omega) outside).trans (tframe p (Or.inr (by omega)))
  have readAfter (p : ℕ) (lo : 128 ≤ p) (hi : p < 259) :
      clean p=t2 p := cleanFrame p lo (Or.inl (by omega))
  have stableRead (p : ℕ) (lo : 128 ≤ p) (hi : p < 259) (same : p < 190 ∨ 192 < p) :
      clean p=m p := (readAfter p lo hi).trans (tframe p same)
  have conf : MultiplyConfiguration clean r left right output tmp modulus w :=
    ⟨⟨(stableRead 189 (by decide) (by decide) (by decide)).trans controls.count,
      (readAfter 190 (by decide) (by decide)).trans ready190,
      (readAfter 191 (by decide) (by decide)).trans ready191,
      (readAfter 192 (by decide) (by decide)).trans ready192,
      (stableRead 186 (by decide) (by decide) (by decide)).trans controls.stride⟩,
      (stableRead 183 (by decide) (by decide) (by decide)).trans controls.temporary,
      (stableRead 184 (by decide) (by decide) (by decide)).trans controls.divisor,
      (stableRead 185 (by decide) (by decide) (by decide)).trans controls.width,
      (stableRead 240 (by decide) (by decide) (by decide)).trans controls.zero,
      (stableRead 241 (by decide) (by decide) (by decide)).trans controls.one,
      (stableRead 242 (by decide) (by decide) (by decide)).trans controls.seed⟩
  have keptVector {s : ℕ} {v : Fin r→ℕ} (vec : VectorWord m s w v)
      (base : 259 ≤ s) (sep : separate s (vectorCells r w) output (vectorCells r w)) :
      VectorWord clean s w v := by
    intro i
    apply (vec i).transport
    intro j hj
    obtain ⟨lower,upper⟩ := coefficient_below s w i
    exact vecFrame _ (by omega) (by rcases sep with h|h <;> omega)
  have nWords : NaturalWord clean modulus w n := by
    apply controls.divisorWord.transport
    intro j hj
    exact vecFrame _ (by omega) (by rcases layout.modulusOut with h|h <;> omega)
  obtain ⟨final,clock,words⟩ :=
    convolution_core_run convAt layout conf (keptVector aWords aPos layout.leftOut)
      (keptVector bWords bPos layout.rightOut) nWords nPos nFit aRed bRed clearWords
      (fun _ => nPos) heap3 (boundedPath_final cleared)
  refine ⟨final,_,?_,words.words,words.reduced,?_,words.heap,?_⟩
  · have t := boundedPath_trans init (boundedPath_trans cleared clock)
    simpa only [productTicks,Nat.add_assoc,show (controlTape (productWrites ar br cr)).length=3 from rfl,
      show (clearVector 192).length=9 from rfl] using t
  · rw [cyclicMultiply_prefix]
    exact interpret_cyclicMultiply rPos a b
  · intro p lo ctrl ho ht
    have outsideCtrl : ¬(190 ≤ p ∧ p ≤ 192) := fun h => ctrl (Or.inr h)
    exact (words.preserved p lo (fun h => ctrl (Or.inl h)) ho ht).trans
      ((cleanFrame p lo ho).trans (tframe p (by omega)))

end AKS.IntProgram.Cyclic
