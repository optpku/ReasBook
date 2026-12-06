/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicPowerHead

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM CRT.BinaryInverse

def squareBlock : Block := productBlock 200 200 202

def multiplyBase : Block := productBlock 202 201 200

def zeroDigit : Block :=
  ⟨1,fun pc => [.deterministic (.branch .eq (reg 199) (imm 0) (pc+169))]⟩

def jumpOverCopy : Block :=
  ⟨1,fun pc => [jump (pc+10)]⟩

def exponentRound : Block := seq exponentHead (seq squareBlock
  (seq zeroDigit (seq multiplyBase (seq jumpOverCopy (copyVector 202 200)))))

def exponentCore : Block := forBlock 197 196 exponentRound

def exponentRoundTicks (r w : ℕ) : ℕ := 6 + 2*productTicks r w + vectorMoveTicks r w

def exponentCoreTicks (r w L : ℕ) : ℕ := L*(exponentRoundTicks r w+3)+2

def powerChanges (p : ℕ) : Prop := productChanges p ∨ 197 ≤ p ∧ p ≤ 199

def powerFrame (m out : Memory) (a s r w tmp : ℕ) : Prop :=
  ∀ p, 128 ≤ p → ¬powerChanges p →
    (p < a ∨ a+vectorCells r w ≤ p) → (p < s ∨ s+vectorCells r w ≤ p) →
    (p < tmp ∨ tmp+2*w ≤ p) → out p=m p

structure PowerGeometry (r a b s tmp nBase w L Lenv stop B : ℕ) (rPos : 0 < r) : Prop where
  squaring : CyclicMultiplyLayout r a a s tmp nBase w Lenv stop B rPos
  multiplying : CyclicMultiplyLayout r s b a tmp nBase w Lenv stop B rPos
  baseSquare : separate b (vectorCells r w) s (vectorCells r w)
  archiveRoom : nBase+L ≤ B
  squareRoom : s+vectorCells r w ≤ B
  accumulatorRoom : a+vectorCells r w ≤ B
  squareHeap : s+vectorCells r w ≤ stop
  accumulatorHeap : a+vectorCells r w ≤ stop

structure PowerControls (m : Memory) (n r a b s tmp nBase w L : ℕ) : Prop where
  arith : ProductControls m n r tmp nBase w
  archive : m 195=(nBase:ℤ)
  len : m 196=(L:ℤ)
  acc : m 200=(a:ℤ)
  fixed : m 201=(b:ℤ)
  sq : m 202=(s:ℤ)
  bits : NaturalWord m nBase L n

private theorem reg_power_frame {m out : Memory} {a s r w tmp p : ℕ}
    (frame : powerFrame m out a s r w tmp) (apos : 259 ≤ a) (spos : 259 ≤ s) (tpos : 259 ≤ tmp)
    (lo : 128 ≤ p) (hi : p < 259) (free : ¬powerChanges p) : out p=m p :=
  frame p lo free (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

private theorem reg_product_frame {m out : Memory} {c r w tmp p : ℕ}
    (frame : productFrame m out c r w tmp) (cpos : 259 ≤ c) (tpos : 259 ≤ tmp)
    (lo : 128 ≤ p) (hi : p < 259) (free : ¬productChanges p) : out p=m p :=
  frame p lo free (Or.inl (by omega)) (Or.inl (by omega))

private theorem unchanged_power_n {m out : Memory} {a s r w w' tmp nBase n : ℕ}
    (frame : powerFrame m out a s r w tmp) (basePos : 259 ≤ nBase)
    (as : separate nBase w' a (vectorCells r w)) (ss : separate nBase w' s (vectorCells r w))
    (ts : separate nBase w' tmp (2*w)) (word : NaturalWord m nBase w' n) :
    NaturalWord out nBase w' n := by
  apply word.transport
  intro i hi
  apply frame _ (by omega) (by unfold powerChanges productChanges multiplyChanges addressReg;omega)
  · rcases as with h|h <;> omega
  · rcases ss with h|h <;> omega
  · rcases ts with h|h <;> omega

private theorem unchanged_power_base {m out : Memory} {a b s r w tmp : ℕ} {v : Fin r→ℕ}
    (frame : powerFrame m out a s r w tmp) (bpos : 259 ≤ b)
    (as : separate b (vectorCells r w) a (vectorCells r w))
    (ss : separate b (vectorCells r w) s (vectorCells r w))
    (ts : separate b (vectorCells r w) tmp (2*w)) (word : VectorWord m b w v) :
    VectorWord out b w v := by
  intro i
  obtain ⟨lo,cap⟩ := coefficient_below b w i
  apply (word i).transport
  intro j hj
  apply frame _ (by omega) (by unfold powerChanges productChanges multiplyChanges addressReg;omega)
  · rcases as with h|h <;> omega
  · rcases ss with h|h <;> omega
  · rcases ts with h|h <;> omega

private theorem product_conserved {m out : Memory} {r c tmp nBase w n : ℕ}
    (frame : productFrame m out c r w tmp)
    (controls : ProductControls m n r tmp nBase w)
    (cpos : 259 ≤ c) (tpos : 259 ≤ tmp) (npos : 259 ≤ nBase)
    (nc : separate nBase w c (vectorCells r w)) (nt : separate nBase w tmp (2*w)) :
    ProductControls out n r tmp nBase w := by
  have same (p : ℕ) (label : p=189 ∨ p=183 ∨ p=184 ∨ p=185 ∨ p=186 ∨ p=194 ∨ 240 ≤ p ∧ p ≤ 242) :
      out p=m p := reg_product_frame frame cpos tpos (by omega) (by omega)
        (by unfold productChanges multiplyChanges addressReg;omega)
  have nWords : NaturalWord out nBase w n := by
    apply controls.divisorWord.transport
    intro i hi
    apply frame _ (by omega) (by unfold productChanges multiplyChanges addressReg;omega)
    · rcases nc with h|h <;> omega
    · rcases nt with h|h <;> omega
  exact ⟨(same 189 (by decide)).trans controls.count,
    (same 183 (by decide)).trans controls.temporary,(same 184 (by decide)).trans controls.divisor,
    (same 185 (by decide)).trans controls.width,(same 186 (by decide)).trans controls.stride,
    (same 194 (by decide)).trans controls.span,nWords,
    (same 240 (by decide)).trans controls.zero,(same 241 (by decide)).trans controls.one,
    (same 242 (by decide)).trans controls.seed⟩

private theorem jump_after_product {P : Program} {pc B : ℕ} {m : Memory}
    (loc : Occurs P pc jumpOverCopy) (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+10,m⟩ 1 B := by
  have h : P.getD pc .halt=.branch .eq (imm 0) (imm 0) (pc+10) := by
    simpa [jumpOverCopy,jump,deterministicCode] using loc ⟨0,by decide⟩
  apply unchangedStep _ safe
  rw [step,h]
  rfl

theorem digit_accepts (n i : ℕ) : bit n i=0 ∨ bit n i=1 := bit_binary _ _


private theorem bits_preserved_by_head {m out : Memory} {base w n : ℕ}
    (word : NaturalWord m base w n) (big : 259 ≤ base)
    (head : ∀ a, a ≠ 198 → a ≠ 199 → out a=m a) : NaturalWord out base w n :=
  word.transport (fun i _ => head (base+i) (by omega) (by omega))

private theorem vector_preserved_by_head {m out : Memory} {base w r : ℕ} {v : Fin r → ℕ}
    (word : VectorWord m base w v) (big : 259 ≤ base)
    (head : ∀ a, a ≠ 198 → a ≠ 199 → out a=m a) : VectorWord out base w v :=
  fun i => bits_preserved_by_head (word i) (by have := (coefficient_below base w i).1;omega) head

private theorem loop_sized {body : Block} (counter limit : ℕ)
    (h : SizedBlock body) : SizedBlock (forBlock counter limit body) := by
  intro pc
  have len : (body.emit (pc+2)).length=body.length := by simpa [deterministicCode] using h (pc+2)
  simp [forBlock,up,blocks,seq,put,bump,ar,op,loopUntil,empty,jump,
    deterministicCode,len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

set_option maxHeartbeats 1000000 in
theorem cyclic_product_sized (a b c : ℕ) : SizedBlock (productBlock a b c) := by
  have cc : SizedBlock coefficientUpdate := seq_sized (fun _ => rfl) (fun _ => rfl)
  have aa : SizedBlock addressedUpdate := seq_sized (fun _ => rfl) cc
  have cs : SizedBlock convolutionCore := loop_sized 187 189 (loop_sized 188 189 aa)
  exact seq_sized (fun _ => rfl) (seq_sized (fun _ => rfl) cs)

theorem exponent_round_sized : SizedBlock exponentRound :=
  seq_sized (fun _ => rfl) (seq_sized (cyclic_product_sized 200 200 202)
    (seq_sized (fun _ => rfl) (seq_sized (cyclic_product_sized 202 201 200)
      (seq_sized (fun _ => rfl) (fun _ => rfl)))))

theorem exponent_core_sized : SizedBlock exponentCore := loop_sized 197 196 exponent_round_sized

structure ExponentRoundSites (P : Program) (pc : ℕ) : Prop where
  head : Occurs P pc exponentHead
  square : Occurs P (pc+4) squareBlock
  zero : Occurs P (pc+171) zeroDigit
  multiply : Occurs P (pc+172) multiplyBase
  skip : Occurs P (pc+339) jumpOverCopy
  copy : Occurs P (pc+340) (copyVector 202 200)

private theorem exponent_round_sites {P : Program} {pc : ℕ} (loc : Occurs P pc exponentRound) :
    ExponentRoundSites P pc := by
  obtain ⟨headAt,trailing⟩ := occurs_seq
    (a:=exponentHead) (b:=seq squareBlock (seq zeroDigit (seq multiplyBase (seq jumpOverCopy (copyVector 202 200))))) loc rfl
  obtain ⟨squareAt,afterSquare⟩ := occurs_seq
    (a:=squareBlock) (b:=seq zeroDigit (seq multiplyBase (seq jumpOverCopy (copyVector 202 200))))
    trailing (cyclic_product_sized 200 200 202 _)
  obtain ⟨choose,branches⟩ := occurs_seq
    (a:=zeroDigit) (b:=seq multiplyBase (seq jumpOverCopy (copyVector 202 200))) afterSquare rfl
  obtain ⟨mulAt,jumpCopy⟩ := occurs_seq
    (a:=multiplyBase) (b:=seq jumpOverCopy (copyVector 202 200)) branches (cyclic_product_sized 202 201 200 _)
  obtain ⟨jumpAt,copyAt⟩ := occurs_seq
    (a:=jumpOverCopy) (b:=copyVector 202 200) jumpCopy rfl
  exact ⟨headAt,squareAt,choose,mulAt,jumpAt,copyAt⟩

set_option maxHeartbeats 2100000 in
theorem exponent_round_run {P : Program} {pc n r a b s tmp nBase w L Lenv stop B i : ℕ}
    {m : Memory} {rPos : 0 < r} {acc base : Fin r → ℕ}
    (loc : Occurs P pc exponentRound)
    (layout : PowerGeometry r a b s tmp nBase w L Lenv stop B rPos)
    (controls : PowerControls m n r a b s tmp nBase w L)
    (accWord : VectorWord m a w acc) (baseWord : VectorWord m b w base)
    (accRed : ∀ j, acc j < n) (baseRed : ∀ j, base j < n) (nPos : 0 < n) (nFit : 2*n ≤ 2^w)
    (cursor : m 197=(i:ℤ)) (iFits : i < L) (heap : BinaryHeap stop m) (bound : StoreBound B m) :
    ∃ out v, BoundedPath P ⟨pc,m⟩ ⟨pc+349,out⟩ (exponentRoundTicks r w) B ∧
      VectorWord out a w v ∧ (∀ j,v j < n) ∧ BinaryHeap stop out ∧ out 197=(i:ℤ) ∧
      (interpret (n:=n) v = (interpret (n:=n) acc)^2 *
        if bit n (L-(i+1))=0 then 1 else interpret (n:=n) base) ∧
      powerFrame m out a s r w tmp := by
  let ii : Fin r := ⟨0,rPos⟩
  have square0 := layout.squaring.fits ii ii
  have mul0 := layout.multiplying.fits ii ii
  have aPos : 259 ≤ a := by simpa [ii,coefficientAddress] using square0.multiply.qBig
  have bPos : 259 ≤ b := by simpa [ii,coefficientAddress] using mul0.multiply.curBig
  have sPos : 259 ≤ s := by simpa [ii,coefficientAddress] using mul0.multiply.qBig
  have tPos : 259 ≤ tmp := square0.numeratorFits.1
  have nBasePos : 259 ≤ nBase := square0.divisorFits.1
  obtain ⟨headAt,squareAt,choose,mulAt,jumpAt,copyAt⟩ := exponent_round_sites loc
  obtain ⟨h,readHead,digit,headFrame⟩ := exponent_head_run headAt iFits controls.archive controls.len
    cursor controls.bits nBasePos layout.archiveRoom bound
  have headStable (p : ℕ) (hp : p < 198 ∨ 199 < p) : h p=m p :=
    headFrame p (by omega) (by omega)
  have hControl : ProductControls h n r tmp nBase w :=
    ⟨(headStable _ (by decide)).trans controls.arith.count,
      (headStable _ (by decide)).trans controls.arith.temporary,
      (headStable _ (by decide)).trans controls.arith.divisor,
      (headStable _ (by decide)).trans controls.arith.width,
      (headStable _ (by decide)).trans controls.arith.stride,
      (headStable _ (by decide)).trans controls.arith.span,
      bits_preserved_by_head controls.arith.divisorWord nBasePos headFrame,
      (headStable _ (by decide)).trans controls.arith.zero,
      (headStable _ (by decide)).trans controls.arith.one,
      (headStable _ (by decide)).trans controls.arith.seed⟩
  have hA : h 200=(a:ℤ) := (headStable _ (by decide)).trans controls.acc
  have hS : h 202=(s:ℤ) := (headStable _ (by decide)).trans controls.sq
  have hHeap : BinaryHeap stop h := by
    intro j low cap
    rw [headStable j (Or.inr (by omega))]
    exact heap j low cap
  have hAcc := vector_preserved_by_head accWord aPos headFrame
  have hBase := vector_preserved_by_head baseWord bPos headFrame
  have sqAt : Occurs P (pc+4) (productBlock 200 200 202) := squareAt
  obtain ⟨q,v,sqRun,sqWords,sqRed,sqProof,sqHeap,sqFrame⟩ :=
    product_run 200 200 202 sqAt hA hA hS
      (by intro j hj; simp at hj; omega)
      layout.squaring hControl hAcc hAcc nPos nFit accRed accRed layout.squareRoom layout.squareHeap
      hHeap (boundedPath_final readHead)
  have preRun : BoundedPath P ⟨pc,m⟩ ⟨pc+171,q⟩ (4+productTicks r w) B := by
    simpa [Nat.add_assoc] using boundedPath_trans readHead sqRun
  have qSafe := boundedPath_final preRun
  have qReg (p : ℕ) (hi : 197 ≤ p ∧ p ≤ 202) : q p=h p :=
    reg_product_frame sqFrame sPos tPos (by omega) (by omega)
      (by unfold productChanges multiplyChanges addressReg;omega)
  have guard : P.getD (pc+171) .halt=.branch .eq (reg 199) (imm 0) (pc+340) := by
    have g := choose ⟨0,by decide⟩
    simpa [zeroDigit,deterministicCode,Nat.add_assoc] using g
  have keepSq (p : ℕ) (lo : 128 ≤ p) (free : ¬powerChanges p)
      (hs : p < s ∨ s+vectorCells r w ≤ p) (ht : p < tmp ∨ tmp+2*w ≤ p) : q p=m p :=
    (sqFrame p lo (fun h0 => free (Or.inl h0)) hs ht).trans
      (headFrame p (fun e => by subst p;exact free (Or.inr (by decide))) (fun e => by subst p;exact free (Or.inr (by decide))))
  rcases bit_binary n (L-(i+1)) with isZero|isOne
  · have branch : BoundedPath P ⟨pc+171,q⟩ ⟨pc+340,q⟩ 1 B := by
      apply unchangedStep _ qSafe
      have q0 : q 199=0 := (qReg _ (by decide)).trans (digit.trans isZero)
      rw [step,guard]
      simp [ANTLocal.IntRAM.read,q0,comparison]
    have cpAt : Occurs P (pc+340) (copyVector 202 200) := copyAt
    have qctl := product_conserved sqFrame hControl sPos tPos nBasePos
      layout.squaring.modulusOut layout.squaring.modulusTmp
    have sep : a ≤ s ∨ s+vectorCells r w ≤ a := by rcases layout.squaring.leftOut with e|e <;> omega
    obtain ⟨out,cpRun,words,heap2,cpFrame⟩ :=
      copy_vector_run cpAt ((qReg _ (by decide)).trans hS) ((qReg _ (by decide)).trans hA) qctl.span
        (by decide) sPos aPos layout.squareHeap layout.squareRoom layout.accumulatorRoom sep sqWords sqHeap qSafe
    have cpKeep (p : ℕ) (lo : 128 ≤ p) (ha : p < a ∨ a+vectorCells r w ≤ p) :
        out p=q p :=
      cpFrame.frame p (by change p ≠ 121;omega) (by change p ≠ 122;omega) (by change p ≠ 123;omega) ha
    refine ⟨out,v,?_,words,sqRed,heap2,?_,?_,?_⟩
    · apply boundedPath_mono _ (show (4+productTicks r w)+(1+vectorMoveTicks r w) ≤ exponentRoundTicks r w by unfold exponentRoundTicks;omega)
      simpa [Nat.add_assoc] using boundedPath_trans preRun (boundedPath_trans branch cpRun)
    · exact (cpKeep _ (by decide) (Or.inl (by omega))).trans
        ((qReg _ (by decide)).trans ((headStable _ (by decide)).trans cursor))
    · simpa [isZero,pow_two] using sqProof
    · intro p lo free ha hs ht
      exact (cpKeep p lo ha).trans (keepSq p lo free hs ht)
  · have branch : BoundedPath P ⟨pc+171,q⟩ ⟨pc+172,q⟩ 1 B := by
      apply unchangedStep _ qSafe
      have q1 : q 199=1 := (qReg _ (by decide)).trans (digit.trans isOne)
      rw [step,guard]
      simp [ANTLocal.IntRAM.read,q1,comparison]
    have mulSite : Occurs P (pc+172) (productBlock 202 201 200) := mulAt
    have qctl := product_conserved sqFrame hControl sPos tPos nBasePos
      layout.squaring.modulusOut layout.squaring.modulusTmp
    have bWords : VectorWord q b w base := by
      intro i
      apply (hBase i).transport
      intro j hj
      obtain ⟨lo,hi⟩ := coefficient_below b w i
      apply sqFrame _ (by omega) (by unfold productChanges multiplyChanges addressReg;omega)
      · rcases layout.baseSquare with e|e <;> omega
      · rcases layout.multiplying.rightTmp with e|e <;> omega
    obtain ⟨out,result,mulRun,words,reduced,mulProof,newHeap,mulFrame⟩ :=
      product_run 202 201 200 mulSite ((qReg _ (by decide)).trans hS)
        ((qReg _ (by decide)).trans ((headStable _ (by decide)).trans controls.fixed))
        ((qReg _ (by decide)).trans hA)
        (by intro j hj; simp at hj; omega)
        layout.multiplying qctl sqWords bWords nPos nFit sqRed baseRed layout.accumulatorRoom
        layout.accumulatorHeap sqHeap qSafe
    have jAt : Occurs P (pc+339) jumpOverCopy := jumpAt
    have skip := jump_after_product jAt (boundedPath_final mulRun)
    refine ⟨out,result,?_,words,reduced,newHeap,?_,?_,?_⟩
    · apply boundedPath_mono _ (show (4+productTicks r w)+(1+(productTicks r w+1)) ≤ exponentRoundTicks r w by unfold exponentRoundTicks;omega)
      simpa [Nat.add_assoc] using boundedPath_trans preRun (boundedPath_trans branch (boundedPath_trans mulRun skip))
    · have keep : out 197=q 197 := reg_product_frame mulFrame aPos tPos (by decide) (by decide)
        (by unfold productChanges multiplyChanges addressReg;omega)
      exact keep.trans ((qReg _ (by decide)).trans ((headStable _ (by decide)).trans cursor))
    · rw [if_neg (by omega : bit n (L-(i+1)) ≠ 0),mulProof,sqProof,pow_two]
    · intro p lo free ha hs ht
      exact (mulFrame p lo (fun h => free (Or.inl h)) ha ht).trans (keepSq p lo free hs ht)


private theorem power_frame_counter {m out : Memory} {a s r w tmp : ℕ} {z : ℤ}
    (frame : powerFrame m out a s r w tmp) :
    powerFrame m (Function.update out 197 z) a s r w tmp := by
  intro p lo free ha hs ht
  rw [Function.update_of_ne (by rintro rfl;exact free (Or.inr (by decide)))]
  exact frame p lo free ha hs ht

private theorem bounded_bits_width {a s w w' t : ℕ} (h : w' ≤ w) (sep : separate a w s t) :
    separate a w' s t := by
  rcases sep with h0|h0
  · exact Or.inl (by omega)
  · exact Or.inr h0

private theorem controls_live {m out : Memory} {n r a b s tmp nBase w L : ℕ}
    (ctr : PowerControls m n r a b s tmp nBase w L)
    (frame : powerFrame m out a s r w tmp)
    (apos : 259 ≤ a) (spos : 259 ≤ s) (tpos : 259 ≤ tmp) (npos : 259 ≤ nBase) (lw : L ≤ w)
    (na : separate nBase w a (vectorCells r w)) (ns : separate nBase w s (vectorCells r w))
    (nt : separate nBase w tmp (2*w)) :
    PowerControls out n r a b s tmp nBase w L := by
  have keep (p : ℕ)
      (fixed : p=183 ∨ p=184 ∨ p=185 ∨ p=186 ∨ p=189 ∨
        194 ≤ p ∧ p ≤ 196 ∨ 200 ≤ p ∧ p ≤ 202 ∨ 240 ≤ p ∧ p ≤ 242) : out p=m p :=
    reg_power_frame frame apos spos tpos (by omega) (by omega)
      (by unfold powerChanges productChanges multiplyChanges addressReg;omega)
  have keepWord := unchanged_power_n frame npos na ns nt ctr.arith.divisorWord
  refine ⟨⟨(keep 189 (by decide)).trans ctr.arith.count,
    (keep 183 (by decide)).trans ctr.arith.temporary,(keep 184 (by decide)).trans ctr.arith.divisor,
    (keep 185 (by decide)).trans ctr.arith.width,(keep 186 (by decide)).trans ctr.arith.stride,
    (keep 194 (by decide)).trans ctr.arith.span,keepWord,
    (keep 240 (by decide)).trans ctr.arith.zero,(keep 241 (by decide)).trans ctr.arith.one,
    (keep 242 (by decide)).trans ctr.arith.seed⟩,
    (keep 195 (by decide)).trans ctr.archive,(keep 196 (by decide)).trans ctr.len,
    (keep 200 (by decide)).trans ctr.acc,(keep 201 (by decide)).trans ctr.fixed,
    (keep 202 (by decide)).trans ctr.sq,?_⟩
  exact unchanged_power_n frame npos (bounded_bits_width lw na) (bounded_bits_width lw ns)
    (bounded_bits_width lw nt) ctr.bits

private theorem stored_counter {m : Memory} {a r w : ℕ} {v : Fin r → ℕ} {z : ℤ}
    (after : 259 ≤ a) (vec : VectorWord m a w v) :
    VectorWord (Function.update m 197 z) a w v := by
  intro j
  apply (vec j).transport
  intro p hp
  have := (coefficient_below a w j).1
  exact Function.update_of_ne (by omega) _ _

private theorem heap_counter {m : Memory} {stop : ℕ} {z : ℤ}
    (heap : BinaryHeap stop m) : BinaryHeap stop (Function.update m 197 z) := by
  intro p lo hi
  rw [Function.update_of_ne (by omega)]
  exact heap p lo hi

private theorem advance_power {n r L i : ℕ} (h : i < L) (x : CongruenceRing n r) :
    (x^(n/2^(L-i)))^2 * (if bit n (L-(i+1))=0 then 1 else x) =
      x^(n/2^(L-(i+1))) := by
  let d := (n/2^(L-(i+1)))%2
  have dlt : d < 2 := Nat.mod_lt _ (by decide)
  have dCase : d=0 ∨ d=1 := by omega
  rw [←pow_mul,exponent_head_arithmetic h,Nat.mul_comm 2]
  rcases dCase with e|e
  · simp [bit,show (n/2^(L-(i+1)))%2=0 from e]
  · simp [bit,show (n/2^(L-(i+1)))%2=1 from e,pow_succ]

set_option maxHeartbeats 2100000 in
theorem exponent_core_run {P : Program} {pc n r a b s tmp nBase w L Lenv stop B : ℕ}
    {m : Memory} {rPos : 0 < r} {acc base : Fin r → ℕ}
    (loc : Occurs P pc exponentCore)
    (layout : PowerGeometry r a b s tmp nBase w L Lenv stop B rPos)
    (controls : PowerControls m n r a b s tmp nBase w L)
    (accWord : VectorWord m a w acc) (baseWord : VectorWord m b w base)
    (accRed : ∀ j,acc j < n) (baseRed : ∀ j,base j < n)
    (accValue : interpret (n:=n) acc=1) (nPos : 0 < n) (nFit : 2*n ≤ 2^w)
    (lenWidth : L ≤ w) (heap : BinaryHeap stop m) (bound : StoreBound B m) :
    ∃ out v, BoundedPath P ⟨pc,m⟩ ⟨pc+353,out⟩ (exponentCoreTicks r w L) B ∧
      VectorWord out a w v ∧ (∀ j,v j < n) ∧ BinaryHeap stop out ∧
      interpret (n:=n) v = (interpret (n:=n) base)^n ∧ powerFrame m out a s r w tmp := by
  let zero : Fin r := ⟨0,rPos⟩
  have sq0 := layout.squaring.fits zero zero
  have mul0 := layout.multiplying.fits zero zero
  have aPos : 259 ≤ a := by simpa [zero,coefficientAddress] using sq0.multiply.qBig
  have bPos : 259 ≤ b := by simpa [zero,coefficientAddress] using mul0.multiply.curBig
  have sPos : 259 ≤ s := by simpa [zero,coefficientAddress] using mul0.multiply.qBig
  have tPos := sq0.numeratorFits.1
  have nBasePos := sq0.divisorFits.1
  let Inv (i : ℕ) (mx : Memory) : Prop :=
    mx 197=(i:ℤ) ∧ BinaryHeap stop mx ∧ powerFrame m mx a s r w tmp ∧
      ∃ v, VectorWord mx a w v ∧ (∀ j,v j < n) ∧
        interpret (n:=n) v = (interpret (n:=n) base)^(n/2^(L-i))
  have init : Inv 0 (Function.update m 197 0) := by
    refine ⟨by simp,heap_counter heap,power_frame_counter (by intro; exact fun _ _ _ _ _ => rfl),
      acc,stored_counter aPos accWord,accRed,?_⟩
    simp [accValue,Nat.div_eq_of_lt controls.bits.fits]
  have prop (mx : Memory) (f : powerFrame m mx a s r w tmp) :
      PowerControls mx n r a b s tmp nBase w L :=
    controls_live controls f aPos sPos tPos nBasePos lenWidth
      layout.multiplying.modulusOut layout.squaring.modulusOut layout.squaring.modulusTmp
  have last (i : ℕ) (mx : Memory) (h : Inv i mx) : mx 196=(L:ℤ) := (prop mx h.2.2.1).len
  have site : ForSites P pc 197 196 exponentRound := for_sites loc (exponent_round_sized _)
  have iter (i : ℕ) (hi : i < L) (mx : Memory) (inv : Inv i mx) (safe : StoreBound B mx) :
      ∃ my, BoundedPath P ⟨pc+2,mx⟩ ⟨pc+exponentRound.length+2,my⟩ (exponentRoundTicks r w) B ∧
        my 197=(i:ℤ) ∧ Inv (i+1) (Function.update my 197 ((i+1:ℕ):ℤ)) := by
    obtain ⟨ic,hp,fr,v,vw,vr,eval⟩ := inv
    have liveB := unchanged_power_base fr bPos layout.multiplying.rightOut layout.baseSquare
      layout.multiplying.rightTmp baseWord
    obtain ⟨my,result,work,state,reduced,hp',outc,calc',fr'⟩ :=
      exponent_round_run site.bodyAt layout (prop mx fr) vw liveB vr baseRed nPos nFit ic hi hp safe
    have total : powerFrame m my a s r w tmp := by
      intro p lo free ha hs ht
      exact (fr' p lo free ha hs ht).trans (fr p lo free ha hs ht)
    refine ⟨my,by simpa [Nat.add_assoc,show exponentRound.length=349 from rfl] using work,outc,
      by simp,heap_counter hp',power_frame_counter total,result,stored_counter aPos state,reduced,?_⟩
    rw [calc',eval,advance_power hi]
  obtain ⟨out,work,result⟩ :=
    for_run site Inv (by have := layout.archiveRoom;omega) init (fun _ _ h => h.1) last iter bound
  obtain ⟨_,high,frame,v,words,red,eval⟩ := result
  exact ⟨out,v,work,words,red,high,by simpa using eval,frame⟩

end AKS.IntProgram.Cyclic
