/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicMemory

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM
open CRT.BinaryMerge (ControlWrite ControlTrace controlTape controlTape_run)

def exponentHeadWrites : List ControlWrite :=
  [⟨198,.sub,reg 196,reg 197⟩,⟨198,.sub,reg 198,imm 1⟩,
    ⟨198,.add,reg 198,reg 195⟩,⟨199,.add,ind 198,imm 0⟩]

def exponentHead : Block := controlTape exponentHeadWrites

theorem exponent_head_run {P : Program} {pc nBase n len i B : ℕ} {m : Memory}
    (place : Occurs P pc exponentHead) (iFits : i < len)
    (inputBase : m 195=(nBase:ℤ)) (inputLen : m 196=(len:ℤ)) (cursor : m 197=(i:ℤ))
    (word : NaturalWord m nBase len n) (big : 259 ≤ nBase) (room : nBase+len ≤ B)
    (bound : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+4,out⟩ 4 B ∧
      out 199=bit n (len-(i+1)) ∧ ∀ a, a ≠ 198 → a ≠ 199 → out a=m a := by
  let left := len-i
  let pos := left-1
  let addr := nBase+pos
  have hleft : left ≤ len := by dsimp [left];omega
  have hpos : pos < len := by dsimp [pos,left];omega
  have lCast : (len:ℤ)-(i:ℤ)=(left:ℤ) := by rw [←Int.natCast_sub (by omega)]
  have pCast : (left:ℤ)-1=(pos:ℤ) := by
    have h : 1 ≤ left := by dsimp [left];omega
    rw [show (1:ℤ)=((1:ℕ):ℤ) from rfl,←Int.natCast_sub h]
  have addressDigit : m addr=bit n pos := by exact word.digits pos hpos
  have smallDigit : (bit n pos).natAbs ≤ B := by
    rcases bit_binary n pos with h|h <;> rw [h] <;> simp <;> omega
  let m1 := Function.update m 198 (left:ℤ)
  let m2 := Function.update m1 198 (pos:ℤ)
  let m3 := Function.update m2 198 (addr:ℤ)
  let m4 := Function.update m3 199 (bit n pos)
  have trace : ControlTrace B exponentHeadWrites m m4 := by
    unfold exponentHeadWrites
    refine .next (x:=(len:ℤ)) (y:=(i:ℤ)) (z:=(left:ℤ)) (congrArg some inputLen)
      (congrArg some cursor) (by simp [arithmetic,lCast]) ?_ ?_
    · simpa using (show left ≤ B by omega)
    refine .next (x:=(left:ℤ)) (y:=1) (z:=(pos:ℤ)) (by simp [ANTLocal.IntRAM.read]) rfl
      (by simp [arithmetic,pCast]) ?_ ?_
    · simpa using (show pos ≤ B by omega)
    refine .next (x:=(pos:ℤ)) (y:=(nBase:ℤ)) (z:=(addr:ℤ)) (by simp [ANTLocal.IntRAM.read])
      (by simp [ANTLocal.IntRAM.read,inputBase]) (by simp [arithmetic,addr,add_comm]) ?_ ?_
    · simpa using (show addr ≤ B by dsimp [addr];omega)
    refine .next (x:=bit n pos) (y:=0) (z:=bit n pos) ?_ rfl (by simp [arithmetic])
      smallDigit (.empty _)
    have no : addr ≠ 198 := by dsimp [addr];omega
    simp [ANTLocal.IntRAM.read,address,m1,m2,m3,no,addressDigit]
  have get : m4 199=bit n (len-(i+1)) := by
    have same : pos=len-(i+1) := by dsimp [pos,left];omega
    simp [m4,same]
  exact ⟨m4,controlTape_run _ _ _ _ _ _ place trace bound,get,fun a h0 h1 => by
    simp [m1,m2,m3,m4,Function.update_of_ne h0,Function.update_of_ne h1]⟩

theorem exponent_head_arithmetic {n len i : ℕ} (iFits : i < len) :
    n/2^(len-(i+1))=2*(n/2^(len-i))+(n/2^(len-(i+1)))%2 := by
  have hs : len-(i+1)+1=len-i := by omega
  have div := Nat.mod_add_div (n/2^(len-(i+1))) 2
  rw [Nat.div_div_eq_div_mul,←pow_succ,hs] at div
  omega

end AKS.IntProgram.Cyclic
