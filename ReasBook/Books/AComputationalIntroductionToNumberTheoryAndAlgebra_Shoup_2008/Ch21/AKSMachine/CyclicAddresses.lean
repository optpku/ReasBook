/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicMemory

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BinaryMerge (ControlWrite ControlTrace controlTape controlTape_run)

abbrev rowRegister := 187
abbrev columnRegister := 188
abbrev degreeRegister := 189
abbrev leftRegister := 190
abbrev rightRegister := 191
abbrev outputRegister := 192

def wrappedIndex {r : ℕ} (rPos : 0 < r) (n : ℕ) : Fin r := ⟨n % r, Nat.mod_lt n rPos⟩

def addressWrites : List ControlWrite :=
  [⟨180,.mul,reg 187,reg 186⟩, ⟨180,.add,reg 180,reg 190⟩,
   ⟨181,.mul,reg 188,reg 186⟩, ⟨181,.add,reg 181,reg 191⟩,
   ⟨182,.add,reg 187,reg 188⟩, ⟨193,.div,reg 182,reg 189⟩,
   ⟨193,.mul,reg 193,reg 189⟩, ⟨182,.sub,reg 182,reg 193⟩,
   ⟨182,.mul,reg 182,reg 186⟩, ⟨182,.add,reg 182,reg 192⟩]

def addressedUpdate : Block := seq (controlTape addressWrites) coefficientUpdate

structure AddressControls (m : Memory) (r left right out w : ℕ) : Prop where
  degree : m 189 = (r:ℤ)
  left : m 190 = (left:ℤ)
  right : m 191 = (right:ℤ)
  output : m 192 = (out:ℤ)
  stride : m 186 = ((2*w:ℕ):ℤ)

structure AddressBounds {r : ℕ} (i j k : Fin r) (left right out w B : ℕ) : Prop where
  aBound : coefficientAddress left w i ≤ B
  bBound : coefficientAddress right w j ≤ B
  cBound : coefficientAddress out w k ≤ B
  degreeBound : 2*r ≤ B

set_option maxHeartbeats 1300000 in
theorem address_writes_trace {r : ℕ} (rPos : 0 < r)
    (B left right out w : ℕ) (m : Memory) (i j : Fin r)
    (inputs : AddressControls m r left right out w)
    (ir : m 187 = (i.val:ℤ)) (jr : m 188 = (j.val:ℤ))
    (limits : AddressBounds i j (wrappedIndex rPos (i.val+j.val)) left right out w B) :
    ∃ stage, ControlTrace B addressWrites m stage ∧
      stage 180 = (coefficientAddress left w i : ℤ) ∧
      stage 181 = (coefficientAddress right w j : ℤ) ∧
      stage 182 = (coefficientAddress out w (wrappedIndex rPos (i.val+j.val)) : ℤ) := by
  let k := wrappedIndex rPos (i.val+j.val)
  let h := (i.val+j.val)/r
  have size := Nat.mod_add_div (i.val+j.val) r
  have iRoom := i.isLt
  have jRoom := j.isLt
  have degRoom := limits.degreeBound
  have iAdd : i.val+j.val ≤ B := by omega
  have hMul : h*r ≤ i.val+j.val := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hBound : h ≤ B := (Nat.div_le_self _ _).trans iAdd
  have kSize : i.val+j.val-h*r=k.val := by
    change i.val+j.val - ((i.val+j.val)/r)*r = (i.val+j.val)%r
    rw [Nat.mul_comm ((i.val+j.val)/r) r]
    omega
  have hInt : ((i.val:ℤ)+(j.val:ℤ)) - (h:ℤ)*(r:ℤ) = (k.val:ℤ) := by
    have b : ↑(i.val+j.val) - ↑(h*r) = (k.val:ℤ) := by rw [←Int.natCast_sub hMul, kSize]
    simpa using b
  have floor : ((i.val:ℤ)+(j.val:ℤ)).fdiv (r:ℤ) = (h:ℤ) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),← Int.natCast_add,← Int.natCast_ediv]
  have ai : i.val*(2*w) ≤ B := (Nat.le_add_left _ _).trans limits.aBound
  have aj : j.val*(2*w) ≤ B := (Nat.le_add_left _ _).trans limits.bBound
  have ak : k.val*(2*w) ≤ B := (Nat.le_add_left _ _).trans limits.cBound
  have kk : k.val ≤ B := by have := k.isLt; omega
  let m1 := Function.update m 180 ((i.val*(2*w):ℕ):ℤ)
  let m2 := Function.update m1 180 (coefficientAddress left w i:ℤ)
  let m3 := Function.update m2 181 ((j.val*(2*w):ℕ):ℤ)
  let m4 := Function.update m3 181 (coefficientAddress right w j:ℤ)
  let m5 := Function.update m4 182 ((i.val+j.val:ℕ):ℤ)
  let m6 := Function.update m5 193 (h:ℤ)
  let m7 := Function.update m6 193 ((h*r:ℕ):ℤ)
  let m8 := Function.update m7 182 (k.val:ℤ)
  let m9 := Function.update m8 182 ((k.val*(2*w):ℕ):ℤ)
  let m10 := Function.update m9 182 (coefficientAddress out w k:ℤ)
  refine ⟨m10,?_,?_,?_,?_⟩
  · unfold addressWrites
    refine .next (x := (i.val:ℤ)) (y := ((2*w:ℕ):ℤ)) (z := ((i.val*(2*w):ℕ):ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (ai)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic]
    refine .next (x := ((i.val*(2*w):ℕ):ℤ)) (y := (left:ℤ)) (z := (coefficientAddress left w i:ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (limits.aBound)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic,coefficientAddress,add_comm]
    refine .next (x := (j.val:ℤ)) (y := ((2*w:ℕ):ℤ)) (z := ((j.val*(2*w):ℕ):ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (aj)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic]
    refine .next (x := ((j.val*(2*w):ℕ):ℤ)) (y := (right:ℤ)) (z := (coefficientAddress right w j:ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (limits.bBound)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic,coefficientAddress,add_comm]
    refine .next (x := (i.val:ℤ)) (y := (j.val:ℤ)) (z := ((i.val+j.val:ℕ):ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (iAdd)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic]
    refine .next (x := ((i.val+j.val:ℕ):ℤ)) (y := (r:ℤ)) (z := (h:ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (hBound)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic,floor,show r ≠ 0 by omega]
    refine .next (x := (h:ℤ)) (y := (r:ℤ)) (z := ((h*r:ℕ):ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (hMul.trans iAdd)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic]
    refine .next (x := ((i.val+j.val:ℕ):ℤ)) (y := ((h*r:ℕ):ℤ)) (z := (k.val:ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (kk)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic,hInt]
    refine .next (x := (k.val:ℤ)) (y := ((2*w:ℕ):ℤ)) (z := ((k.val*(2*w):ℕ):ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (ak)) ?_
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic]
    refine .next (x := ((k.val*(2*w):ℕ):ℤ)) (y := (out:ℤ)) (z := (coefficientAddress out w k:ℤ)) ?_ ?_ ?_
      (by simpa only [Int.natAbs_natCast] using (limits.cBound)) (.empty _)
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [ANTLocal.IntRAM.read,ir,jr,inputs.degree,inputs.left,inputs.right,inputs.output,inputs.stride]
    · simp [arithmetic,coefficientAddress,add_comm]
  · simp [m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,k]
  · simp [m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,k]
  · simp [m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,k]

abbrev addressReg (p : ℕ) : Prop := p=180 ∨ p=181 ∨ p=182 ∨ p=193

def addressedTicks (w : ℕ) := 10 + coefficientTicks w

set_option maxHeartbeats 1000000 in
theorem addressed_update_run {r : ℕ} (rPos : 0 < r)
    (P : Program) (pc left right output tmp modulus w Lenv stop B n x y c : ℕ)
    (m : Memory) (i j : Fin r) (loc : Occurs P pc addressedUpdate)
    (inputs : AddressControls m r left right output w)
    (ir : m 187 = (i.val:ℤ)) (jr : m 188 = (j.val:ℤ))
    (tmpReg : m 183 = (tmp:ℤ)) (modReg : m 184 = (modulus:ℤ)) (wReg : m 185 = (w:ℤ))
    (zeroReg : m CRT.BitRAM.regZero = 0) (oneReg : m CRT.BitRAM.regOne = 1)
    (seedReg : m CRT.BitRAM.regSeed = 260) (degreeBound : 2*r ≤ B)
    (layout : CoefficientLayout (coefficientAddress left w i) (coefficientAddress right w j)
      (coefficientAddress output w (wrappedIndex rPos (i.val+j.val))) tmp modulus w Lenv stop B)
    (xm : CRT.BitRAM.NaturalWord m (coefficientAddress left w i) w x)
    (ym : CRT.BitRAM.NaturalWord m (coefficientAddress right w j) (2*w) y)
    (cm : CRT.BitRAM.NaturalWord m (coefficientAddress output w (wrappedIndex rPos (i.val+j.val))) (2*w) c)
    (nm : CRT.BitRAM.NaturalWord m modulus w n)
    (nPos : 0 < n) (nFit : 2*n ≤ 2^w) (hx : x < n) (hy : y < n) (hc : c < n)
    (heap : BinaryHeap stop m) (bound : StoreBound B m) :
    let out := coefficientAddress output w (wrappedIndex rPos (i.val+j.val))
    ∃ final, BoundedPath P ⟨pc,m⟩ ⟨pc+147,final⟩ (addressedTicks w) B ∧
      CRT.BitRAM.NaturalWord final out (2*w) ((c+x*y)%n) ∧
      BinaryHeap stop final ∧ (∀ p, 128 ≤ p → ¬addressReg p → (p < out ∨ out+w ≤ p) →
        (p < tmp ∨ tmp+2*w ≤ p) → final p=m p) := by
  let k := wrappedIndex rPos (i.val+j.val)
  let a := coefficientAddress left w i
  let b := coefficientAddress right w j
  let out := coefficientAddress output w k
  change ∃ final, BoundedPath P ⟨pc,m⟩ ⟨pc+147,final⟩ (addressedTicks w) B ∧
    CRT.BitRAM.NaturalWord final out (2*w) ((c+x*y)%n) ∧
    BinaryHeap stop final ∧ (∀ p, 128 ≤ p → ¬addressReg p → (p < out ∨ out+w ≤ p) →
      (p < tmp ∨ tmp+2*w ≤ p) → final p=m p)
  have addressFits : AddressBounds i j k left right output w B :=
    ⟨by have := layout.multiply.qRoom;omega,by have := layout.multiply.curRoom;omega,
      by exact Nat.le_trans (Nat.le_add_right _ _) layout.multiply.addendRoom,degreeBound⟩
  obtain ⟨stage,trace,addrA,addrB,addrOut⟩ :=
    address_writes_trace rPos B left right output w m i j inputs ir jr addressFits
  have saved (p : ℕ) (hi : ¬addressReg p) : stage p=m p := by
    apply trace.frame
    simp only [addressWrites,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    unfold addressReg at hi
    tauto
  have upper (p : ℕ) (hi : 259 ≤ p) : stage p=m p :=
    saved p (by unfold addressReg;omega)
  have controls : CoefficientControls stage a b out tmp modulus w :=
    ⟨addrA,addrB,addrOut,(saved 183 (by decide)).trans tmpReg,
      (saved 184 (by decide)).trans modReg,(saved 185 (by decide)).trans wReg,
      (saved 186 (by decide)).trans inputs.stride,(saved CRT.BitRAM.regZero (by decide)).trans zeroReg,
      (saved CRT.BitRAM.regOne (by decide)).trans oneReg,(saved CRT.BitRAM.regSeed (by decide)).trans seedReg⟩
  obtain ⟨ctlAt,crtAt⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq
    (a:=controlTape addressWrites) (b:=coefficientUpdate) loc rfl
  have prep : BoundedPath P ⟨pc,m⟩ ⟨pc+10,stage⟩ 10 B := controlTape_run _ _ _ _ _ _ ctlAt trace bound
  have sumheap : BinaryHeap stop stage := by
    intro p lo hi
    rw [upper p lo]
    exact heap p lo hi
  obtain ⟨final,work,nword,newHeap,frame⟩ :=
    coefficient_update_run P (pc+10) a b out tmp modulus w Lenv stop B stage x y c n crtAt layout controls
      (xm.transport (fun p _ => upper (a+p) (by have := layout.multiply.qBig;omega)))
      (ym.transport (fun p _ => upper (b+p) (by have := layout.multiply.curBig;omega)))
      (cm.transport (fun p _ => upper (out+p) (by have low : 259 ≤ out := layout.remainderFits.1; omega)))
      (nm.transport (fun p _ => upper (modulus+p) (by have := layout.divisorFits.1;omega)))
      nPos nFit hx hy hc sumheap (boundedPath_final prep)
  refine ⟨final,by simpa [addressedTicks,Nat.add_assoc] using boundedPath_trans prep work,nword,newHeap,?_⟩
  intro p hi hctrl ho ht
  exact (frame p hi ho ht).trans (saved p hctrl)

end AKS.IntProgram.Cyclic
