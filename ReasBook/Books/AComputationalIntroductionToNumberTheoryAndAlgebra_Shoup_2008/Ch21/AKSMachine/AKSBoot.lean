/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_2_1_Admissibility

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

def copySetup : Program :=
  [.arithmetic .add (reg 2) (imm 2) (dst 1),
   .arithmetic .mul (reg 2) (imm 2) (dst 0),
   .arithmetic .add (reg 0) (imm 1023) (dst 0)]

def copyFinish : Program :=
  [.arithmetic .add (reg 0) (imm 2) (dst inputBaseReg),
   .arithmetic .add (reg 0) (imm 1) (dst 0),
   .arithmetic .add (imm 0) (imm 0) (.indirect 0),
   assign (reg 2) inputLengthReg,
   .arithmetic .add (reg inputBaseReg) (reg inputLengthReg) (dst workBaseReg),
   .arithmetic .add (reg workBaseReg) (imm 64) (dst workBaseReg),
   .arithmetic .mul (reg inputLengthReg) (reg inputLengthReg) (dst orderBoundReg),
   .arithmetic .mul (reg orderBoundReg) (imm 4) (dst orderBoundReg)]

/-- Relocate the serialized binary input to a private area before writing the
low registers used by the arithmetic blocks. -/
def bootCode : Program := copySetup ++ CRT.SerialIO.copyCode 3 ++ copyFinish

abbrev bootLength := (16 : ℕ)

theorem bootCode_length : bootCode.length=bootLength := rfl

theorem serialized_input {n : ℕ} (hn : n≠0) :
    serialize [(n:ℤ)] = [1,0,(n.size:ℤ)] ++ (binaryDigits n).map Int.ofNat := by
  simp [serialize,serializeInteger,digits_length hn]

theorem input_length {n : ℕ} (hn : n≠0) :
    (serialize [(n:ℤ)]).length=n.size+3 := by
  simp [serialized_input hn,digits_length hn,Nat.add_comm] <;> omega

theorem raw_length_value {n : ℕ} (hn : n≠0) :
    inputMemory [(n:ℤ)] 2=(n.size:ℤ) := by
  rw [inputMemory,serialized_input hn]
  rfl

theorem raw_digit {n : ℕ} (hn : n≠0) (i : ℕ) :
    inputMemory [(n:ℤ)] (3+i)=((binaryDigits n).getD i 0 : ℤ) := by
  rw [inputMemory,serialized_input hn, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show [1,0,(n.size:ℤ)].length ≤ 3+i by simp)]
  change (((binaryDigits n).map Int.ofNat)[3+i-3]?).getD 0 =
    ((binaryDigits n).getD i 0 : ℤ)
  rw [show 3+i-3=i by omega,List.getElem?_map,List.getD_eq_getElem?_getD]
  cases (binaryDigits n)[i]? <;> rfl

private theorem copySetup_run (P : Program) (L B : ℕ) (m : Memory)
    (placed : Placed P 0 copySetup) (width : m 2=(L:ℤ)) (safe : StoreBound B m)
    (room : 1023+2*L ≤ B) :
    ∃ a, BoundedPath P ⟨0,m⟩ ⟨3,a⟩ 3 B ∧
      a 1=(L+2:ℕ) ∧ a 0=(1023+2*L:ℕ) ∧ ∀ i ≥ 2, a i=m i := by
  let a := Function.update m 1 ((L+2:ℕ):ℤ)
  let b := Function.update a 0 ((2*L:ℕ):ℤ)
  let c := Function.update b 0 ((1023+2*L:ℕ):ℤ)
  have fa := placed 0 (by decide)
  have fb := placed 1 (by decide)
  have fc := placed 2 (by decide)
  have pa : BoundedPath P ⟨0,m⟩ ⟨1,a⟩ 1 B := by
    apply registerWrite_path fa (x:=(L:ℤ)) (y:=2)
    · exact congrArg some width
    · rfl
    · simp [arithmetic]
    · rfl
    · exact safe
    · rw [Int.natAbs_natCast]; omega
  have pb : BoundedPath P ⟨1,a⟩ ⟨2,b⟩ 1 B := by
    apply registerWrite_path fb (x:=(L:ℤ)) (y:=2)
    · simp [ANTLocal.IntRAM.read,a,width]
    · rfl
    · simp [arithmetic]; ring
    · rfl
    · exact boundedPath_final pa
    · rw [Int.natAbs_natCast]; omega
  have pc : BoundedPath P ⟨2,b⟩ ⟨3,c⟩ 1 B := by
    apply registerWrite_path fc (x:=((2*L:ℕ):ℤ)) (y:=1023)
    · simp [ANTLocal.IntRAM.read,b]
    · rfl
    · simp [arithmetic]; ring
    · rfl
    · exact boundedPath_final pb
    · change ((1023+2*L:ℕ):ℤ).natAbs ≤ B
      rw [Int.natAbs_natCast]; exact room
  exact ⟨c,boundedPath_trans (boundedPath_trans pa pb) pc, by simp [c,b,a],by simp [c],
    fun i hi => by simp [a,b,c,Function.update_of_ne (show i ≠ 0 by omega),
      Function.update_of_ne (show i ≠ 1 by omega)]⟩

private theorem copyFinish_run (P : Program) (n B : ℕ) (m : Memory)
    (placed : Placed P 8 copyFinish)
    (ptr : m 0=((1022+n.size:ℕ):ℤ)) (len : m 2=(n.size:ℤ))
    (word : Word n (inputBase n.size) m) (safe : StoreBound B m)
    (bits : ∀ i ≥ 259, i≠1023+n.size → 0 ≤ m i ∧ m i ≤ 1)
    (room : workBase n.size + degreeBound n + 2 ≤ B) :
    ∃ a, BoundedPath P ⟨8,m⟩ ⟨bootLength,a⟩ 8 B ∧ SavedInput n a ∧ HighBits a := by
  let L := n.size
  let a := Function.update m inputBaseReg (inputBase L:ℤ)
  let ptrMemory := Function.update a 0 ((1023+L:ℕ):ℤ)
  let b := Function.update ptrMemory (1023+L) 0
  let c := Function.update b inputLengthReg (L:ℤ)
  let d := Function.update c workBaseReg ((inputBase L+L:ℕ):ℤ)
  let e := Function.update d workBaseReg (workBase L:ℤ)
  let f := Function.update e orderBoundReg ((L*L:ℕ):ℤ)
  let out := Function.update f orderBoundReg (degreeBound n:ℤ)
  have hL : 1022+L ≥ 1022 := by omega
  have hdegree : L*L ≤ degreeBound n := by
    unfold degreeBound
    change L*L ≤ 4*L^2
    rw [pow_two]; omega
  have hroom : inputBase L + L + 64 + degreeBound n + 2 ≤ B := by
    exact room
  have pa : BoundedPath P ⟨8,m⟩ ⟨9,a⟩ 1 B := by
    apply registerWrite_path (placed 0 (by decide)) (x:=((1022+L:ℕ):ℤ)) (y:=2)
    · exact congrArg some ptr
    · rfl
    · simp [arithmetic,inputBase]; ring
    · rfl
    · exact safe
    · rw [Int.natAbs_natCast]
      dsimp [inputBase] at *
      omega
  have pptr : BoundedPath P ⟨9,a⟩ ⟨10,ptrMemory⟩ 1 B := by
    apply registerWrite_path (placed 1 (by decide)) (x:=((1022+L:ℕ):ℤ)) (y:=1)
    · change some (a 0) = some ((1022+L:ℕ):ℤ)
      simp [a,inputBaseReg,ptr,L]
    · rfl
    · simp [arithmetic]; ring
    · rfl
    · exact boundedPath_final pa
    · rw [Int.natAbs_natCast]; dsimp [inputBase] at hroom;omega
  have pb : BoundedPath P ⟨10,ptrMemory⟩ ⟨11,b⟩ 1 B := by
    apply registerWrite_path (placed 2 (by decide)) (x:=0) (y:=0)
    · rfl
    · rfl
    · rfl
    · apply indirect_address
      simp [ptrMemory]
    · exact boundedPath_final pptr
    · simp
  have pc : BoundedPath P ⟨11,b⟩ ⟨12,c⟩ 1 B := by
    apply assign_path (placed 3 (by decide))
    · change some (b 2) = some (L:ℤ)
      simpa [b,ptrMemory,a,inputBaseReg,Function.update_of_ne (show 2≠1023+L by omega)] using len
    · exact boundedPath_final pb
    · rw [Int.natAbs_natCast]; omega
  have pd : BoundedPath P ⟨12,c⟩ ⟨13,d⟩ 1 B := by
    apply registerWrite_path (placed 4 (by decide)) (x:=(inputBase L:ℤ)) (y:=(L:ℤ))
    · simp [ANTLocal.IntRAM.read,c,b,ptrMemory,a,inputBaseReg,inputLengthReg,
        Function.update_of_ne (show 50≠1023+L by omega)]
    · simp [ANTLocal.IntRAM.read,c]
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final pc
    · rw [Int.natAbs_natCast]; omega
  have pe : BoundedPath P ⟨13,d⟩ ⟨14,e⟩ 1 B := by
    apply registerWrite_path (placed 5 (by decide)) (x:=((inputBase L+L:ℕ):ℤ)) (y:=64)
    · simp [ANTLocal.IntRAM.read,d]
    · rfl
    · simp [arithmetic,workBase]
    · rfl
    · exact boundedPath_final pd
    · rw [Int.natAbs_natCast]; dsimp [workBase]; omega
  have pf : BoundedPath P ⟨14,e⟩ ⟨15,f⟩ 1 B := by
    apply registerWrite_path (placed 6 (by decide)) (x:=(L:ℤ)) (y:=(L:ℤ))
    · simp [ANTLocal.IntRAM.read,e,d,c,workBaseReg,inputLengthReg]
    · simp [ANTLocal.IntRAM.read,e,d,c,workBaseReg,inputLengthReg]
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final pe
    · rw [Int.natAbs_natCast]; omega
  have pg : BoundedPath P ⟨15,f⟩ ⟨16,out⟩ 1 B := by
    apply registerWrite_path (placed 7 (by decide)) (x:=((L*L:ℕ):ℤ)) (y:=4)
    · simp [ANTLocal.IntRAM.read,f]
    · rfl
    · simp [arithmetic,degreeBound,L]; ring
    · rfl
    · exact boundedPath_final pf
    · rw [Int.natAbs_natCast]; omega
  have high (i : ℕ) (hi : i ≥ 259) : out i=b i := by
    simp [out,f,e,d,c,orderBoundReg,workBaseReg,inputLengthReg,
      Function.update_of_ne (show i≠53 by omega),Function.update_of_ne (show i≠52 by omega),
      Function.update_of_ne (show i≠51 by omega)]
  refine ⟨out,boundedPath_trans pa (boundedPath_trans (boundedPath_trans pptr pb) (boundedPath_trans pc
    (boundedPath_trans pd (boundedPath_trans pe (boundedPath_trans pf pg))))),⟨?_,?_,?_,?_,?_⟩,?_⟩
  · simp [out,f,e,d,c,b,ptrMemory,a,inputBaseReg,inputLengthReg,workBaseReg,orderBoundReg,
      Function.update_of_ne (show 50≠1023+L by omega)]
    exact_mod_cast rfl
  · simp [out,f,e,d,c,inputLengthReg,workBaseReg,orderBoundReg,L]
  · simp [out,f,e,workBaseReg,orderBoundReg,L]
  · simp [out]
  · intro i hi
    have large : inputBase L+i ≥ 259 := by dsimp [inputBase];omega
    rw [high _ large]
    simpa [b,ptrMemory,a,inputBaseReg,Function.update_of_ne (show inputBase L+i≠1023+L by
      dsimp [inputBase];omega),Function.update_of_ne (show inputBase L+i≠50 by omega), Function.update_of_ne (show inputBase L+i≠0 by omega)] using word i hi
  · intro i hi
    rw [high _ hi]
    by_cases target : i=1023+L
    · simp [b,target]
    · simpa [b,ptrMemory,a,inputBaseReg,Function.update_of_ne target,
        Function.update_of_ne (show i≠50 by omega), Function.update_of_ne (show i≠0 by omega)] using bits i hi target

theorem boot_run (P : Program) (n B : ℕ) (hn : 1 < n) (placed : Placed P 0 bootCode)
    (room : workBase n.size + degreeBound n + 2 ≤ B) :
    ∃ m, BoundedPath P ⟨0,inputMemory [(n:ℤ)]⟩ ⟨bootLength,m⟩ (5*n.size+17) B ∧
      SavedInput n m ∧ HighBits m := by
  let L := n.size
  let orig := inputMemory [(n:ℤ)]
  have hn0 : n≠0 := by omega
  have wide : 1023+2*L ≤ B := by
    dsimp [workBase,inputBase] at room
    omega
  obtain ⟨start,tail⟩ := placed_append (xs:=copySetup ++ CRT.SerialIO.copyCode 3) (ys:=copyFinish) placed
  obtain ⟨setup,trace⟩ := placed_append (xs:=copySetup) (ys:=CRT.SerialIO.copyCode 3) start
  have located : CRT.SerialIO.CopyLocated P 3 := fun i => trace i.val (by change i.val < 5; exact i.isLt)
  obtain ⟨a,pathA,src,dst,frame⟩ := copySetup_run P L B orig setup (raw_length_value hn0)
    (CRT.SerialIO.canonicalStoreBound _ _ (by rw [input_length hn0];omega)) wide
  obtain ⟨b,pathB,_,ptr,data,kept⟩ := CRT.SerialIO.copy_run P 3 (L+2) (1021+L) B a
    located (by omega) (by omega) (by omega) src (by convert dst using 2 <;> omega)
    (boundedPath_final pathA)
  have eqPtr : b 0 = ((1022+L:ℕ):ℤ) := by convert ptr using 2 <;> omega
  have eqLen : b 2=(L:ℤ) := (kept 2 (by omega) (Or.inl (by omega))).trans
    ((frame 2 (by omega)).trans (raw_length_value hn0))
  have words : Word n (inputBase L) b := by
    intro i hi
    change i < L at hi
    have atBit := data (3+i) (by omega) (by omega)
    rw [show 3+i+(1021+L)=inputBase L+i by dsimp [inputBase];omega,frame _ (by omega)] at atBit
    change b (inputBase L + i) = inputMemory [(n:ℤ)] (3+i) at atBit
    rw [raw_digit hn0] at atBit
    exact atBit
  have origBits (i : ℕ) (hi : i ≥ 259) : 0 ≤ a i ∧ a i ≤ 1 := by
    have three : 3 ≤ i := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le three
    rw [frame _ (by omega)]
    change 0 ≤ inputMemory [(n:ℤ)] (3+j) ∧ inputMemory [(n:ℤ)] (3+j) ≤ 1
    rw [raw_digit hn0]
    have h := binary_digit_lt_two n j
    exact ⟨by positivity,by exact_mod_cast (show (binaryDigits n).getD j 0 ≤ 1 by omega)⟩
  have bits (i : ℕ) (hi : i ≥ 259) (ne : i≠1023+L) : 0 ≤ b i ∧ b i ≤ 1 := by
    by_cases outside : i < 2+(1021+L) ∨ L+2+(1021+L) < i
    · rw [kept i (by omega) outside]
      exact origBits i hi
    · have low : inputBase L ≤ i := by dsimp [inputBase];omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le low
      have hj : j < n.size := by
        change j < L
        dsimp [inputBase] at outside
        omega
      rw [words j hj]
      have h := binary_digit_lt_two n j
      exact ⟨by positivity,by exact_mod_cast (show (binaryDigits n).getD j 0 ≤ 1 by omega)⟩
  obtain ⟨m,pathM,saved,heap⟩ := copyFinish_run P n B b tail eqPtr eqLen words
    (boundedPath_final pathB) bits room
  exact ⟨m,boundedPath_mono (boundedPath_trans pathA (boundedPath_trans pathB pathM))
    (by change 3+(5*(L+2-1)+1+8) ≤ 5*L+17; omega),saved,heap⟩

end AKS.IntProgram
