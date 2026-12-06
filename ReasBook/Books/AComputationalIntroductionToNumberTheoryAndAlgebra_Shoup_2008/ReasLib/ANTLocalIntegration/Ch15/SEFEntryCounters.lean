/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectionLayout
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryBuffers
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFEntryCounters
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BinaryMerge SEFProduct SEFCollection
open CRT.BitRAM (regZero regOne regSeed)

def writes:List ControlWrite:=[
  ⟨199,.add,reg 26,imm 0⟩,
  ⟨200,.add,reg 26,imm 0⟩,
  ⟨205,.sub,reg 26,reg 198⟩,
  ⟨207,.add,reg 205,imm 2⟩,
  ⟨205,.add,reg 205,imm 1⟩,
  ⟨202,.add,reg 207,imm 1⟩,
  ⟨202,.mul,reg 202,reg 205⟩,
  ⟨202,.add,reg 202,reg 200⟩,
  ⟨206,.mul,reg 207,reg 196⟩,
  ⟨206,.add,reg 206,reg 202⟩,
  ⟨212,.add,reg 206,imm 0⟩,
  ⟨214,.add,reg 200,imm 0⟩,
  ⟨215,.add,reg 202,imm 0⟩,
  ⟨213,.add,reg 205,reg 207⟩,
  ⟨213,.mul,reg 213,reg 207⟩,
  ⟨213,.add,reg 213,reg 206⟩,
  ⟨204,.add,imm 0,imm 0⟩]

theorem counters_run (P:Program) (pc t y w B:ℕ) (m:Memory)
    (loc:Occurs P pc (controlTape writes)) (width:0<w) (base:binaryStop w ≤ t)
    (endAt:m 26=(exponents t y:ℤ)) (table:m 198=(t:ℤ)) (ports:Ports m w)
    (room:flags t y w+rowCount y ≤ B) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+17,z⟩ 17 B ∧ Ports z w ∧ Counters t y w 0 z ∧
      z 198=(t:ℤ) ∧ z 199=(exponents t y:ℤ) ∧ z 200=(exponents t y:ℤ) ∧
      z 212=(matrix t y w:ℤ) ∧ z 213=(flags t y w:ℤ) ∧
      z 214=(exponents t y:ℤ) ∧ z 215=(roots t y:ℤ) ∧
      (∀i,259 ≤ i→z i=m i):=by
  let k:=primeCount y
  let d:=columns y
  let N:=rowCount y
  let E:=exponents t y
  let R:=roots t y
  let M:=matrix t y w
  let F:=flags t y w
  have a1:E ≤ R:=Nat.le_add_right ..
  have a2:R ≤ M:=Nat.le_add_right ..
  have a3:M ≤ F:=Nat.le_add_right ..
  have a4:k ≤ N:=by dsimp [k,N,rowCount];omega
  have a5:d ≤ N:=by dsimp [d,N,columns,rowCount];omega
  have a6:(N+1)*d ≤ R:=Nat.le_add_left ..
  have a7:N*w ≤ M:=Nat.le_add_left ..
  have a8:N*(d+N) ≤ F:=Nat.le_add_left ..
  have a9:d+N ≤ N*(d+N):=Nat.le_mul_of_pos_left _ (by dsimp [N,rowCount];omega)
  have a10:t ≤ E:=Nat.le_add_right ..
  let m1:=Function.update m 199 ((E:ℕ):ℤ)
  let m2:=Function.update m1 200 ((E:ℕ):ℤ)
  let m3:=Function.update m2 205 ((k:ℕ):ℤ)
  let m4:=Function.update m3 207 ((N:ℕ):ℤ)
  let m5:=Function.update m4 205 ((d:ℕ):ℤ)
  let m6:=Function.update m5 202 ((N+1:ℕ):ℤ)
  let m7:=Function.update m6 202 (((N+1)*d:ℕ):ℤ)
  let m8:=Function.update m7 202 ((R:ℕ):ℤ)
  let m9:=Function.update m8 206 ((N*w:ℕ):ℤ)
  let m10:=Function.update m9 206 ((M:ℕ):ℤ)
  let m11:=Function.update m10 212 ((M:ℕ):ℤ)
  let m12:=Function.update m11 214 ((E:ℕ):ℤ)
  let m13:=Function.update m12 215 ((R:ℕ):ℤ)
  let m14:=Function.update m13 213 ((d+N:ℕ):ℤ)
  let m15:=Function.update m14 213 ((N*(d+N):ℕ):ℤ)
  let m16:=Function.update m15 213 ((F:ℕ):ℤ)
  let m17:=Function.update m16 204 ((0:ℕ):ℤ)
  have trace:ControlTrace B writes m m17:=by
    apply ControlTrace.next (x:=((E:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((E:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change E ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 1) m1 m17
    apply ControlTrace.next (x:=((E:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((E:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change E ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 2) m2 m17
    apply ControlTrace.next (x:=((E:ℕ):ℤ)) (y:=((t:ℕ):ℤ)) (z:=((k:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> omega
    · change k ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 3) m3 m17
    apply ControlTrace.next (x:=((k:ℕ):ℤ)) (y:=((2:ℕ):ℤ)) (z:=((N:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change N ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 4) m4 m17
    apply ControlTrace.next (x:=((k:ℕ):ℤ)) (y:=((1:ℕ):ℤ)) (z:=((d:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change d ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 5) m5 m17
    apply ControlTrace.next (x:=((N:ℕ):ℤ)) (y:=((1:ℕ):ℤ)) (z:=((N+1:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change N+1 ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 6) m6 m17
    apply ControlTrace.next (x:=((N+1:ℕ):ℤ)) (y:=((d:ℕ):ℤ)) (z:=(((N+1)*d:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change (N+1)*d ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 7) m7 m17
    apply ControlTrace.next (x:=(((N+1)*d:ℕ):ℤ)) (y:=((E:ℕ):ℤ)) (z:=((R:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change R ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 8) m8 m17
    apply ControlTrace.next (x:=((N:ℕ):ℤ)) (y:=((w:ℕ):ℤ)) (z:=((N*w:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change N*w ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 9) m9 m17
    apply ControlTrace.next (x:=((N*w:ℕ):ℤ)) (y:=((R:ℕ):ℤ)) (z:=((M:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change M ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 10) m10 m17
    apply ControlTrace.next (x:=((M:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((M:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change M ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 11) m11 m17
    apply ControlTrace.next (x:=((E:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((E:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change E ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 12) m12 m17
    apply ControlTrace.next (x:=((R:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((R:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change R ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 13) m13 m17
    apply ControlTrace.next (x:=((d:ℕ):ℤ)) (y:=((N:ℕ):ℤ)) (z:=((d+N:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change d+N ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 14) m14 m17
    apply ControlTrace.next (x:=((d+N:ℕ):ℤ)) (y:=((N:ℕ):ℤ)) (z:=((N*(d+N):ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change N*(d+N) ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 15) m15 m17
    apply ControlTrace.next (x:=((N*(d+N):ℕ):ℤ)) (y:=((M:ℕ):ℤ)) (z:=((F:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change F ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    change ControlTrace B (writes.drop 16) m16 m17
    apply ControlTrace.next (x:=((0:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((0:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [ANTLocal.IntRAM.read,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,endAt,table,ports.width,E,R,M,F,k,d,N]
    · simp [arithmetic,E,R,M,F,k,d,N,exponents,roots,matrix,flags,rowWidth,columns,rowCount] <;> ring
    · change 0 ≤ B
      change F+N ≤ B at room
      dsimp [binaryStop] at base
      have nn:2 ≤ N:=by dsimp [N,rowCount];omega
      omega
    exact .empty _
  have path:=controlTape_run P pc B writes m m17 loc trace safe
  have frame (i:ℕ) (hi:259 ≤ i):m17 i=m i:=by apply trace.frame;simp [writes];omega
  refine ⟨m17,by simpa only [writes,List.length_cons,List.length_nil,Nat.reduceAdd]using path,?_,?_,?_,?_,?_,?_,?_,?_,?_,frame⟩
  · exact ⟨fun i hi=>by
      have stable:m17 (190+i)=m (190+i):=trace.frame (190+i) (by simp [writes];omega)
      exact stable.trans (ports.bankPtr i hi),
      by simpa [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1]using ports.width,by simpa [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1]using ports.wide,
      by simpa [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,regZero]using ports.zero,by simpa [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,regOne]using ports.one,
      by simpa [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,regSeed]using ports.seed⟩
  · constructor <;>simp [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,aAddr,mAddr,R,M,E,k,d,N]
  · simp [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,table,E,R,M,F,k,d,N]
  · simp [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,table,E,R,M,F,k,d,N]
  · simp [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,table,E,R,M,F,k,d,N]
  · simp [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,table,E,R,M,F,k,d,N]
  · simp [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,table,E,R,M,F,k,d,N]
  · simp [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,table,E,R,M,F,k,d,N]
  · simp [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,table,E,R,M,F,k,d,N]
end ANTLocal.Ch15.SEFEntryCounters
end
