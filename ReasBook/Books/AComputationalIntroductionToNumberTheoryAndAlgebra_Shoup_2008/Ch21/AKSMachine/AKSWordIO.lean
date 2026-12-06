/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open CRT.BitRAM (bit NaturalWord bit_binary)

abbrev encodeAt := (210 : ℕ)
abbrev encodeRemaining := (211 : ℕ)
abbrev encodeValue := (212 : ℕ)
abbrev encodeHalf := (213 : ℕ)
abbrev encodeDouble := (214 : ℕ)

def encodeWordCode (entry exit : ℕ) : Program :=
  [.branch .eq (reg encodeRemaining) (imm 0) exit,
   .arithmetic .div (reg encodeValue) (imm 2) (dst encodeHalf),
   .arithmetic .mul (reg encodeHalf) (imm 2) (dst encodeDouble),
   .arithmetic .sub (reg encodeValue) (reg encodeDouble) (.indirect encodeAt),
   assign (reg encodeHalf) encodeValue,
   .arithmetic .add (reg encodeAt) (imm 1) (dst encodeAt),
   .arithmetic .sub (reg encodeRemaining) (imm 1) (dst encodeRemaining),
   jump entry]

theorem digit_half (x i : ℕ) : bit (x/2) i=bit x (i+1) := by
  simp only [bit,Nat.div_div_eq_div_mul,pow_succ,mul_comm (2:ℕ) (2^i)]

private theorem encodeWord_round (P : Program) (entry exit base rem value B : ℕ) (m : Memory)
    (loc : Placed P entry (encodeWordCode entry exit))
    (lo : 259 ≤ base) (cap : base+(rem+1) ≤ B)
    (p : m encodeAt=(base:ℤ)) (w : m encodeRemaining=((rem+1:ℕ):ℤ))
    (v : m encodeValue=(value:ℤ)) (safe : StoreBound B m) :
    ∃ t, BoundedPath P ⟨entry,m⟩ ⟨entry,t⟩ 8 B ∧
      t encodeAt=((base+1:ℕ):ℤ) ∧ t encodeRemaining=(rem:ℤ) ∧
      t encodeValue=((value/2:ℕ):ℤ) ∧
      t base=bit value 0 ∧ (∀ i, (i < 210 ∨ 214 < i) → i≠base → t i=m i) ∧
      (∀ i < base+rem+1, 259 ≤ i → 0 ≤ m i ∧ m i ≤ 1 → 0 ≤ t i ∧ t i ≤ 1) := by
  let x := value/2
  let a := Function.update m encodeHalf (x:ℤ)
  let b := Function.update a encodeDouble ((2*x:ℕ):ℤ)
  let c := Function.update b base (bit value 0)
  let d := Function.update c encodeValue (x:ℤ)
  let e := Function.update d encodeAt ((base+1:ℕ):ℤ)
  let out := Function.update e encodeRemaining (rem:ℤ)
  have small : value ≤ B := by simpa [v] using safe encodeValue
  have calcHalf : (value:ℤ).fdiv 2=(x:ℤ) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0:ℤ) ≤ 2)]
    exact (Int.natCast_ediv value 2).symm
  have dv : value%2+2*x=value := Nat.mod_add_div value 2
  have hproduct : 2*x ≤ B := by omega
  have hx : x ≤ B := by omega
  have hbit : (bit value 0).natAbs ≤ B := by
    rcases bit_binary value 0 with eq|eq <;> rw [eq] <;> simp <;> omega
  have start : BoundedPath P ⟨entry,m⟩ ⟨entry+1,m⟩ 1 B := by
    have f : P.getD entry .halt=.branch .eq (reg encodeRemaining) (imm 0) exit :=
      loc 0 (by simp [encodeWordCode])
    simpa [comparison,show (rem:ℤ)+1≠0 by omega] using
      branch_path f (congrArg some w) rfl safe
  have pa : BoundedPath P ⟨entry+1,m⟩ ⟨entry+2,a⟩ 1 B := by
    apply registerWrite_path (loc 1 (by simp [encodeWordCode])) (x:=(value:ℤ)) (y:=2)
    · exact congrArg some v
    · rfl
    · simp [arithmetic,calcHalf]
    · rfl
    · exact safe
    · simpa using hx
  have pb : BoundedPath P ⟨entry+2,a⟩ ⟨entry+3,b⟩ 1 B := by
    apply registerWrite_path (loc 2 (by simp [encodeWordCode])) (x:=(x:ℤ)) (y:=2)
    · simp [ANTLocal.IntRAM.read,a]
    · rfl
    · simp [arithmetic]; ring
    · rfl
    · exact boundedPath_final pa
    · simpa only [Int.natAbs_natCast] using hproduct
  have pc : BoundedPath P ⟨entry+3,b⟩ ⟨entry+4,c⟩ 1 B := by
    apply registerWrite_path (loc 3 (by simp [encodeWordCode])) (x:=(value:ℤ)) (y:=((2*x:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,b,a,encodeValue,encodeHalf,encodeDouble,v]
    · simp [ANTLocal.IntRAM.read,b]
    · simp [arithmetic,bit]; omega
    · apply indirect_address
      simp [b,a,encodeAt,encodeDouble,encodeHalf,p]
    · exact boundedPath_final pb
    · exact hbit
  have pd : BoundedPath P ⟨entry+4,c⟩ ⟨entry+5,d⟩ 1 B := by
    apply assign_path (loc 4 (by simp [encodeWordCode]))
    · simp [ANTLocal.IntRAM.read,c,b,a,encodeHalf,encodeDouble,
        Function.update_of_ne (show 213≠base by omega)]
    · exact boundedPath_final pc
    · simpa using hx
  have pe : BoundedPath P ⟨entry+5,d⟩ ⟨entry+6,e⟩ 1 B := by
    apply registerWrite_path (loc 5 (by simp [encodeWordCode])) (x:=(base:ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,d,c,b,a,encodeAt,encodeValue,encodeDouble,encodeHalf,
        Function.update_of_ne (show 210≠base by omega),p]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final pd
    · rw [Int.natAbs_natCast]; omega
  have pf : BoundedPath P ⟨entry+6,e⟩ ⟨entry+7,out⟩ 1 B := by
    apply registerWrite_path (loc 6 (by simp [encodeWordCode])) (x:=((rem+1:ℕ):ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,e,d,c,b,a,encodeRemaining,encodeAt,encodeValue,
        encodeDouble,encodeHalf,Function.update_of_ne (show 211≠base by omega),w]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final pe
    · rw [Int.natAbs_natCast]; omega
  have finish : BoundedPath P ⟨entry+7,out⟩ ⟨entry,out⟩ 1 B :=
    jump_path (loc 7 (by simp [encodeWordCode])) (boundedPath_final pf)
  have dataCell : out base=bit value 0 := by
    simp [out,e,d,c,encodeRemaining,encodeAt,encodeValue,
      Function.update_of_ne (show base≠211 by omega), Function.update_of_ne (show base≠210 by omega),
      Function.update_of_ne (show base≠212 by omega)]
  have fixed (i : ℕ) (h : i < 210 ∨ 214 < i) (ne : i≠base) : out i=m i := by
    simp [out,e,d,c,b,a,encodeRemaining,encodeAt,encodeValue,encodeDouble,encodeHalf,
      Function.update_of_ne (show i≠211 by omega),Function.update_of_ne (show i≠210 by omega),
      Function.update_of_ne (show i≠212 by omega),Function.update_of_ne (show i≠214 by omega),
      Function.update_of_ne (show i≠213 by omega),Function.update_of_ne ne]
  refine ⟨out,boundedPath_trans start (boundedPath_trans pa (boundedPath_trans pb
    (boundedPath_trans pc (boundedPath_trans pd (boundedPath_trans pe
    (boundedPath_trans pf finish)))))),by simp [out,e,encodeRemaining,encodeAt],
    by simp [out],by simp [out,e,d,encodeRemaining,encodeAt,encodeValue,x],
    dataCell,fixed,?_⟩
  intro i _ hi old
  by_cases eq : i=base
  · subst i
    rw [dataCell]
    rcases bit_binary value 0 with eq|eq <;> simp [eq]
  · simpa [fixed _ (.inr (by omega)) eq] using old

theorem encodeWord_run (P : Program) (entry exit base rem value B : ℕ) (m : Memory)
    (loc : Placed P entry (encodeWordCode entry exit))
    (lo : 259 ≤ base) (cap : base+rem ≤ B)
    (p : m encodeAt=(base:ℤ)) (w : m encodeRemaining=(rem:ℤ))
    (v : m encodeValue=(value:ℤ)) (safe : StoreBound B m) :
    ∃ t, BoundedPath P ⟨entry,m⟩ ⟨exit,t⟩ (8*rem+1) B ∧
      (∀ i < rem, t (base+i)=bit value i) ∧
      (∀ i, (i < 210 ∨ 214 < i) → (i < base ∨ base+rem ≤ i) → t i=m i) := by
  induction rem generalizing base value m with
  | zero =>
    have f : P.getD entry .halt=.branch .eq (reg encodeRemaining) (imm 0) exit :=
      loc 0 (by simp [encodeWordCode])
    have pass : BoundedPath P ⟨entry,m⟩ ⟨exit,m⟩ 1 B := by
      simpa [comparison] using branch_path f (congrArg some w) rfl safe
    exact ⟨m,pass,fun _ no => by omega,fun _ _ _ => rfl⟩
  | succ rem ih =>
    obtain ⟨t,once,pp,ww,vv,cell,keep,_⟩ := encodeWord_round P entry exit base rem value B m
      loc lo cap p w v safe
    obtain ⟨out,tail,digits,frame⟩ := ih (base+1) (value/2) t (by omega) (by omega)
      pp ww vv (boundedPath_final once)
    refine ⟨out, boundedPath_mono (boundedPath_trans once tail) (by omega),?_,?_⟩
    · intro j hj
      cases j with
      | zero => simpa using (frame base (.inr (by omega)) (.inl (by omega))).trans cell
      | succ i =>
        rw [show base+(i+1)=base+1+i by omega,digits i (by omega),digit_half]
    · intro i hi apart
      exact (frame i hi (apart.imp (by omega) (by omega))).trans (keep i hi (by
        rcases apart with l|r <;> omega))

theorem encodeWord_binary {m t : Memory} {base length value stop : ℕ}
    (digits : ∀ i < length, t (base+i)=bit value i)
    (frame : ∀ i, (i < 210 ∨ 214 < i) → (i < base ∨ base+length ≤ i) → t i=m i)
    (heap : BinaryHeap stop m) : BinaryHeap stop t := by
  intro i hi hz
  by_cases apart : i < base ∨ base+length ≤ i
  · rw [frame i (.inr (by omega)) apart]
    exact heap i hi hz
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show base ≤ i by omega)
    rw [digits k (by omega)]
    rcases bit_binary value k with hb|hb <;> simp [hb]

end AKS.IntProgram
