/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSWordIO
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicMemory

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Timing
open ANTLocal.RandomIntRAM (deterministicCode)
open CRT.BitRAM (NaturalWord bit)
open Cyclic

def binarySetupCode (baseReg widthReg : ℕ) (value : Operand) : Program :=
  [assign (reg baseReg) encodeAt, assign (reg widthReg) encodeRemaining, assign value encodeValue]

theorem binarySetup_run (P : Program) (pc baseReg widthReg base width x B : ℕ)
    (value : Operand) (m : Memory)
    (loc : Placed P pc (binarySetupCode baseReg widthReg value))
    (w0 : widthReg≠210) (v0 : ∀ u, (∀ i, i≠210 → i≠211 → u i=m i) →
      ANTLocal.IntRAM.read u value=some (x:ℤ))
    (ba : m baseReg=(base:ℤ)) (wi : m widthReg=(width:ℤ))
    (small : x ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+3,out⟩ 3 B ∧
      out encodeAt=(base:ℤ) ∧ out encodeRemaining=(width:ℤ) ∧ out encodeValue=(x:ℤ) ∧
      ∀ i, (i < 210 ∨ 212 < i) → out i=m i := by
  let a := Function.update m encodeAt (base:ℤ)
  let b := Function.update a encodeRemaining (width:ℤ)
  let out := Function.update b encodeValue (x:ℤ)
  have hb : base ≤ B := by simpa [ba] using safe baseReg
  have hw : width ≤ B := by simpa [wi] using safe widthReg
  have pa : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B :=
    assign_path (loc 0 (by simp [binarySetupCode])) (congrArg some ba) safe (by simpa using hb)
  have pb : BoundedPath P ⟨pc+1,a⟩ ⟨pc+2,b⟩ 1 B := by
    apply assign_path (loc 1 (by simp [binarySetupCode]))
    · simp [ANTLocal.IntRAM.read,a,encodeAt,Function.update_of_ne w0,wi]
    · exact boundedPath_final pa
    · simpa using hw
  have pc' : BoundedPath P ⟨pc+2,b⟩ ⟨pc+3,out⟩ 1 B := by
    apply assign_path (loc 2 (by simp [binarySetupCode])) (v0 b (fun i h1 h2 => by
      simp [b,a,encodeAt,encodeRemaining,Function.update_of_ne h1,Function.update_of_ne h2]))
    · exact boundedPath_final pb
    · simpa using small
  refine ⟨out,boundedPath_trans pa (boundedPath_trans pb pc'),?_,?_,?_,?_⟩
  · simp [out,b,a,encodeAt,encodeRemaining,encodeValue]
  · simp [out,b,encodeAt,encodeRemaining,encodeValue]
  · simp [out]
  · intro i hi
    simp [out,b,a,encodeAt,encodeRemaining,encodeValue,
      Function.update_of_ne (show i≠210 by omega),
      Function.update_of_ne (show i≠211 by omega),
      Function.update_of_ne (show i≠212 by omega)]

def stampOneCode (baseReg indexReg : ℕ) : Program :=
  [.arithmetic .mul (reg indexReg) (reg 186) (dst 215),
   .arithmetic .add (reg 215) (reg baseReg) (dst 215),
   .arithmetic .add (imm 1) (imm 0) (.indirect 215)]

theorem stampOne_run (P : Program) (pc baseReg indexReg base w k K : ℕ) (m : Memory)
    (loc : Placed P pc (stampOneCode baseReg indexReg)) (regNe : baseReg≠215)
    (bass : m baseReg=(base:ℤ)) (stride : m 186=((2*w:ℕ):ℤ)) (index : m indexReg=(k:ℤ))
    (higher : 259 ≤ base) (room : base+k*(2*w) ≤ K) (safe : StoreBound K m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+3,out⟩ 3 K ∧ out (base+k*(2*w))=1 ∧
      ∀ i, i≠215 → i≠base+k*(2*w) → out i=m i := by
  let pos := base+k*(2*w)
  let a := Function.update m 215 ((k*(2*w):ℕ):ℤ)
  let b := Function.update a 215 (pos:ℤ)
  let out := Function.update b pos 1
  have posLo : 259 ≤ pos := by dsimp [pos];omega
  have pa : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 K := by
    apply registerWrite_path (loc 0 (by simp [stampOneCode])) (x:=(k:ℤ)) (y:=((2*w:ℕ):ℤ))
    · exact congrArg some index
    · exact congrArg some stride
    · simp [arithmetic]
    · rfl
    · exact safe
    · rw [Int.natAbs_natCast]; omega
  have pb : BoundedPath P ⟨pc+1,a⟩ ⟨pc+2,b⟩ 1 K := by
    apply registerWrite_path (loc 1 (by simp [stampOneCode])) (x:=((k*(2*w):ℕ):ℤ)) (y:=(base:ℤ))
    · simp [ANTLocal.IntRAM.read,a]
    · simp [ANTLocal.IntRAM.read,a,Function.update_of_ne regNe,bass]
    · simp [arithmetic,pos];ring
    · rfl
    · exact boundedPath_final pa
    · rw [Int.natAbs_natCast]; exact room
  have pc' : BoundedPath P ⟨pc+2,b⟩ ⟨pc+3,out⟩ 1 K :=
    registerWrite_path (loc 2 (by simp [stampOneCode])) rfl rfl rfl (indirect_address (r:=215) (by simp [b]))
      (boundedPath_final pb) (by simp;omega)
  exact ⟨out,boundedPath_trans pa (boundedPath_trans pb pc'),by simp [out,pos],fun i hi hu =>
    by simp [out,b,a,pos,Function.update_of_ne hi,Function.update_of_ne hu]⟩

theorem vectorWord_eq_iff {m : Memory} {a b r w : ℕ} {l v : Fin r→ℕ}
    (left : VectorWord m a w l) (right : VectorWord m b w v) (pos : 0 < w) :
    (∀ i < vectorCells r w, m (a+i)=m (b+i)) ↔ l=v := by
  constructor
  · intro h
    funext i
    have aEq := left i
    have bEq := right i
    have digits : ∀ j < 2*w, m (coefficientAddress a w i+j)=m (coefficientAddress b w i+j) := by
      intro j hj
      have row := Nat.mul_le_mul_right (2*w) i.isLt
      rw [Nat.succ_mul] at row
      simpa only [coefficientAddress,Nat.add_assoc] using h (i.val*(2*w)+j) (by
        unfold vectorCells
        omega)
    have same := aEq.transport (fun j hj => (digits j hj).symm)
    exact Int.ofNat.inj (same.value.symm.trans bEq.value)
  · intro same i hi
    let k := i/(2*w)
    let j := i%(2*w)
    have degree : k < r := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
    let ik : Fin r := ⟨k,degree⟩
    have rest : j < 2*w := Nat.mod_lt _ (by omega)
    have sum : k*(2*w)+j=i := by
      have hw := Nat.mod_add_div i (2*w)
      simpa [k,j,Nat.add_comm,Nat.mul_comm] using hw
    have aa := (left ik).digits j rest
    have bb := (right ik).digits j rest
    change m (a+k*(2*w)+j)=_ at aa
    change m (b+k*(2*w)+j)=_ at bb
    rw [Nat.add_assoc,sum] at aa bb
    exact aa.trans (by rw [same]; exact bb.symm)

theorem occurs_of_placed {P : Program} {pc : ℕ}
    {block : ANT.Ch4.TwoSquaresMachine.Assembly.Block}
    (loc : Placed P pc (deterministicCode (block.emit pc)))
    (size : (deterministicCode (block.emit pc)).length = block.length) :
    Occurs P pc block := by
  intro i
  exact loc i.val (by rw [size];exact i.isLt)

def sparseWordCode (pc baseReg : ℕ) (value : Operand) : Program :=
  deterministicCode ((clearVector baseReg).emit pc) ++
    binarySetupCode baseReg 186 value ++ encodeWordCode (pc+12) (pc+20)

theorem sparseWordCode_length (pc baseReg : ℕ) (value : Operand) :
    (sparseWordCode pc baseReg value).length=20 := rfl

def sparseConstant {r : ℕ} (x : ℕ) (i : Fin r) : ℕ := if i.val=0 then x else 0

def sparsePair {r : ℕ} (x k : ℕ) (i : Fin r) : ℕ :=
  if i.val=0 then x else if i.val=k then 1 else 0

theorem sparseWord_run (P : Program) (pc r w baseReg base x stop B : ℕ)
    (m : Memory) (value : Operand)
    (loc : Placed P pc (sparseWordCode pc baseReg value))
    (lowPort : baseReg < 259)
    (port : baseReg∉[121,122,123,186,194,210,211,212,213,214])
    (valueStable : ∀ u, (∀ i, i < 121 ∨ 123 < i → i < 210 ∨ 212 < i →
        (i < base ∨ base+vectorCells r w ≤ i) → u i=m i) →
      ANTLocal.IntRAM.read u value=some (x:ℤ))
    (size : 0 < r) (lo : 259 ≤ base) (cap : base+vectorCells r w ≤ B)
    (stopCap : base+vectorCells r w ≤ stop) (fit : x < 2^(2*w)) (small : x ≤ B)
    (ba : m baseReg=(base:ℤ)) (width : m 186=((2*w:ℕ):ℤ))
    (span : m 194=(vectorCells r w:ℤ))
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+20,out⟩
      (vectorMoveTicks r w+16*w+4) B ∧
      VectorWord out base w (sparseConstant (r:=r) x) ∧ BinaryHeap stop out ∧
      ∀ i, (i < 121 ∨ 123 < i) → (i < 210 ∨ 214 < i) →
        (i < base ∨ base+vectorCells r w ≤ i) → out i=m i := by
  have hport := port
  simp only [List.mem_cons,List.mem_singleton,not_or] at hport
  unfold sparseWordCode at loc
  obtain ⟨clearTape,tail⟩ := placed_append (xs:=deterministicCode ((clearVector baseReg).emit pc))
    (ys:=binarySetupCode baseReg 186 value ++ encodeWordCode (pc+12) (pc+20)) loc
  have clearer : Occurs P pc (clearVector baseReg) := occurs_of_placed clearTape rfl
  obtain ⟨empty,clears,zeroArray,heap0,clearFrame⟩ := clear_vector_run clearer ba span hport.1 lo stopCap cap heap safe
  have frame0 (i : ℕ) (i0 : i < 121 ∨ 123 < i) (away : i < base ∨ base+vectorCells r w ≤ i) :
      empty i=m i := clearFrame.frame i (by change i≠121;omega) (by change i≠122;omega) (by change i≠123;omega) away
  have baseOut : empty baseReg=(base:ℤ) :=
    (frame0 _ (by omega) (.inl (by omega))).trans ba
  have widthOut : empty 186=((2*w:ℕ):ℤ) :=
    (frame0 _ (.inr (by decide)) (.inl (by omega))).trans width
  change Placed P (pc+9) (binarySetupCode baseReg 186 value ++ _) at tail
  obtain ⟨setup,enc⟩ := placed_append tail
  have valueOk (u : Memory) (invar : ∀ i, i≠210 → i≠211 → u i=empty i) :
      ANTLocal.IntRAM.read u value=some (x:ℤ) := by
    apply valueStable u
    intro i a b d
    exact (invar i (by omega) (by omega)).trans (frame0 i a d)
  obtain ⟨mid,prep,cursor,remain,payload,setupFrame⟩ :=
    binarySetup_run P (pc+9) baseReg 186 base (2*w) x B value empty setup (by decide)
      valueOk baseOut widthOut small (boundedPath_final clears)
  have align : pc+9+(binarySetupCode baseReg 186 value).length=pc+12 := by simp [binarySetupCode]
  rw [align] at enc
  have spanLow : 2*w ≤ vectorCells r w := by
    simpa [vectorCells] using Nat.mul_le_mul_right (2*w) (show 1 ≤ r by omega)
  obtain ⟨out,encoded,values,encFrame⟩ := encodeWord_run P (pc+12) (pc+20) base (2*w) x B mid enc
    lo (by omega) cursor remain payload (boundedPath_final prep)
  have frame1 (i : ℕ) (hi : i < 210 ∨ 214 < i) (apart : i < base ∨ base+2*w ≤ i) :
      out i=empty i := (encFrame i hi apart).trans (setupFrame i (by omega))
  have nextHeap : BinaryHeap stop out := by
    apply encodeWord_binary values encFrame
    intro i hi hs
    rw [setupFrame i (.inr (by omega))]
    exact heap0 i hi hs
  refine ⟨out,boundedPath_mono (boundedPath_trans clears
    (boundedPath_trans prep encoded)) (by omega),?_,nextHeap,?_⟩
  · intro i
    by_cases k : i.val=0
    · simpa [sparseConstant,k,coefficientAddress] using
        (show NaturalWord out base (2*w) x from ⟨fit,values⟩)
    · have h : 1 ≤ i.val := by omega
      have step := Nat.mul_le_mul_right (2*w) h
      have outside (j : ℕ) : base+2*w ≤ coefficientAddress base w i+j := by
        simp only [one_mul] at step
        unfold coefficientAddress
        omega
      have copy := zeroArray i
      rw [show (sparseConstant x) i=0 by simp [sparseConstant,k]]
      exact copy.transport (fun j _ => frame1 _ (.inr (by have := outside j;omega))
        (.inr (outside j)))
  · intro i h1 h2 h3
    exact (frame1 i h2 (h3.imp id (by omega))).trans (frame0 i h1 h3)

theorem sparseWord_stamp {m t : Memory} {r w base x k : ℕ} (hw : 0 < w) (hk : 0 < k)
    (init : VectorWord m base w (sparseConstant (r:=r) x))
    (written : t (base+k*(2*w))=1)
    (frame : ∀ i, i≠215 → i≠base+k*(2*w) → t i=m i)
    (lo : 259 ≤ base) :
    VectorWord t base w (sparsePair (r:=r) x k) := by
  intro i
  have lis := coefficient_below base w i
  have li := init i
  by_cases same : i.val=k
  · have isZero : i.val≠0 := by omega
    have hd : coefficientAddress base w i=base+k*(2*w) := by simp [coefficientAddress,same]
    rw [show (sparsePair x k) i=1 by simp [sparsePair,same,isZero,ne_of_gt hk],hd]
    refine ⟨?_,?_⟩
    · exact Nat.one_lt_two_pow (by omega)
    · intro j hj
      cases j with
      | zero => simpa [bit] using written
      | succ j =>
        have pow : 1 < 2^(j+1) := Nat.one_lt_two_pow (by omega)
        rw [frame _ (by omega) (by omega),←hd,li.digits _ hj]
        simp [sparseConstant,isZero,bit,Nat.div_eq_of_lt pow]
  · have row (j : ℕ) (hj : j < 2*w) :
        coefficientAddress base w i+j≠base+k*(2*w) := by
      unfold coefficientAddress
      rcases lt_or_gt_of_ne same with a|b
      · have h := Nat.mul_le_mul_right (2*w) (show i.val+1 ≤ k by omega)
        rw [Nat.add_mul,one_mul] at h
        omega
      · have h := Nat.mul_le_mul_right (2*w) (show k+1 ≤ i.val by omega)
        rw [Nat.add_mul,one_mul] at h
        omega
    rw [show (sparsePair x k) i=(sparseConstant x) i by simp [sparsePair,sparseConstant,same]]
    exact li.transport (fun j hj => frame _ (by omega) (row j hj))



def sparsePairCode (pc baseReg indexReg : ℕ) : Program :=
  sparseWordCode pc baseReg (reg trialReg) ++ stampOneCode baseReg indexReg

theorem sparsePairCode_length (pc baseReg indexReg : ℕ) :
    (sparsePairCode pc baseReg indexReg).length=23 := rfl

theorem sparsePair_run (P : Program) (pc r w baseReg indexReg base x k stop B : ℕ)
    (m : Memory) (loc : Placed P pc (sparsePairCode pc baseReg indexReg))
    (rb : baseReg < 259) (rk : indexReg < 259)
    (port : baseReg ∉ [121,122,123,186,194,210,211,212,213,214,215])
    (pIndex : (indexReg < 121 ∨ 123 < indexReg) ∧ (indexReg < 210 ∨ 214 < indexReg))
    (size : 0 < r) (widthPos : 0 < w) (index : 0 < k) (indexLimit : k < r)
    (lo : 259 ≤ base) (cap : base+vectorCells r w ≤ B)
    (stopCap : base+vectorCells r w ≤ stop) (fit : x < 2^(2*w)) (small : x ≤ B)
    (ba : m baseReg=(base:ℤ)) (width : m 186=((2*w:ℕ):ℤ))
    (span : m 194=(vectorCells r w:ℤ)) (vx : m trialReg=(x:ℤ)) (idx : m indexReg=(k:ℤ))
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+23,out⟩
      (vectorMoveTicks r w+16*w+7) B ∧
      VectorWord out base w (sparsePair (r:=r) x k) ∧ BinaryHeap stop out ∧
      ∀ i, (i < 121 ∨ 123 < i) → (i < 210 ∨ 215 < i) →
        (i < base ∨ base+vectorCells r w ≤ i) → out i=m i := by
  have valid : baseReg ∉ [121,122,123,186,194,210,211,212,213,214] := by
    intro h
    apply port
    simp only [List.mem_cons,List.mem_singleton] at h ⊢
    tauto
  have vectorRange : k*(2*w) < vectorCells r w := by
    unfold vectorCells
    exact Nat.mul_lt_mul_of_pos_right indexLimit (by omega)
  have pos := (Nat.mul_pos index (show 0 < 2*w by omega))
  obtain ⟨first,second⟩ := placed_append (xs:=sparseWordCode pc baseReg (reg trialReg))
    (ys:=stampOneCode baseReg indexReg) loc
  have valueRead (u : Memory) (stable : ∀ i, i < 121 ∨ 123 < i → i < 210 ∨ 212 < i →
      (i < base ∨ base+vectorCells r w ≤ i) → u i=m i) :
      ANTLocal.IntRAM.read u (reg trialReg)=some (x:ℤ) :=
    congrArg some ((stable _ (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl (by change 56 < base;omega))).trans vx)
  obtain ⟨t,prepared,vec,bits,frame⟩ := sparseWord_run P pc r w baseReg base x stop B m
    (reg trialReg) first rb valid valueRead size lo cap stopCap fit small ba width span heap safe
  have pAt : Placed P (pc+20) (stampOneCode baseReg indexReg) := second
  have hports := port
  simp only [List.mem_cons,List.mem_singleton,not_or] at hports
  have ba' : t baseReg=(base:ℤ) := (frame _ (by omega) (by omega) (.inl (by omega))).trans ba
  have width' : t 186=((2*w:ℕ):ℤ) := (frame _ (by decide) (by decide) (.inl (by omega))).trans width
  have idx' : t indexReg=(k:ℤ) := (frame _ pIndex.1 pIndex.2 (.inl (by omega))).trans idx
  obtain ⟨out,wrote,one,stay⟩ := stampOne_run P (pc+20) baseReg indexReg base w k B t
    pAt (by omega) ba' width' idx' lo (by omega) (boundedPath_final prepared)
  refine ⟨out,by simpa [Nat.add_assoc] using boundedPath_trans prepared wrote,
    sparseWord_stamp widthPos index vec one stay lo,?_,?_⟩
  · intro i hi hs
    by_cases e : i=base+k*(2*w)
    · rw [e,one]
      exact ⟨by decide,le_rfl⟩
    · rw [stay i (by omega) e]
      exact bits i hi hs
  · intro i abc d outside
    exact (stay i (by omega) (by rcases outside with e|e <;> omega)).trans
      (frame i abc (by omega) outside)

end AKS.IntProgram
