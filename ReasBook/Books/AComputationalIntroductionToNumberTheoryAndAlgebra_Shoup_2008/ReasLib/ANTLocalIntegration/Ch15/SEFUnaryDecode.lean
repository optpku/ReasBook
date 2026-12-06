/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothPrimeTable
import Mathlib.Tactic
/-! Decode the small smoothness parameter by unit increments, so no
exponentially large scalar appears before enough real work has elapsed.
The large integer to factor is never decoded to a scalar. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFUnaryDecode
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
abbrev value:=220
abbrev limit:=221
abbrev counter:=222
abbrev pointer:=223
abbrev remaining:=224
abbrev bit:=225

def doubleCode (pc:ℕ):Program:=[
  .branch .ge (reg counter) (reg limit) (pc+4),
  .arithmetic .add (reg value) (imm 1) (dst value),
  .arithmetic .add (reg counter) (imm 1) (dst counter),jump pc]

/-- The doubling loop adds one per actual pass; it never materializes a
large double in one instruction. -/
theorem double_loop (P:Program) (pc a i B:ℕ) (m:Memory)
    (loc:Placed P pc (doubleCode pc)) (hi:i≤a) (room:2*a≤B)
    (v:m value=((a+i:ℕ):ℤ)) (l:m limit=(a:ℤ)) (c:m counter=(i:ℤ)) (safe:StoreBound B m):
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+4,z⟩ (4*(a-i)+1) B ∧
      z value=((2*a:ℕ):ℤ) ∧ z counter=(a:ℤ) ∧
      (∀j,j≠value→j≠counter→z j=m j) := by
  have instr (j:Fin 4):P.getD (pc+j.val) .halt=(doubleCode pc).getD j.val .halt:=loc j.val j.isLt
  induction rem:a-i generalizing i m with
  | zero =>
    have eq:i=a:=by omega
    subst i
    have path:=branch_path (instr ⟨0,by decide⟩) (congrArg some c) (congrArg some l) safe
    refine ⟨m,?_,?_,c,fun _ _ _=>rfl⟩
    · simpa [comparison]using path
    · simpa only [two_mul] using v
  | succ k ih =>
    have lt:i<a:=by omega
    have start:=branch_path (instr ⟨0,by decide⟩) (congrArg some c) (congrArg some l) safe
    have p0:BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B:=by simpa [comparison,show ¬ a ≤ i by omega]using start
    let u:=Function.update m value ((a+i+1:ℕ):ℤ)
    have p1:BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,u⟩ 1 B:=registerWrite_path (instr ⟨1,by decide⟩)
      (congrArg some v) (y:=1) rfl (by simp [arithmetic]) rfl safe (by change a+i+1≤B;omega)
    let w:=Function.update u counter ((i+1:ℕ):ℤ)
    have cc:u counter=(i:ℤ):=(Function.update_of_ne (by decide:counter≠value) _ _).trans c
    have p2:BoundedPath P ⟨pc+2,u⟩ ⟨pc+3,w⟩ 1 B:=registerWrite_path (instr ⟨2,by decide⟩)
      (congrArg some cc) (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p1) (by change i+1≤B;omega)
    have p3:BoundedPath P ⟨pc+3,w⟩ ⟨pc,w⟩ 1 B:=jump_path (instr ⟨3,by decide⟩) (boundedPath_final p2)
    have vv:w value=((a+(i+1):ℕ):ℤ):=by simp [w,u,Nat.add_assoc]
    have ll:w limit=(a:ℤ):=by simpa [w,u]using l
    obtain ⟨z,tail,zv,zc,frame⟩:=ih (i+1) w (by omega) vv ll (Function.update_self ..)
      (boundedPath_final p3) (by omega)
    refine ⟨z,boundedPath_mono (boundedPath_trans p0 (boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans p3 tail)))) (by omega),zv,zc,?_⟩
    intro j jv jc
    exact (frame j jv jc).trans ((Function.update_of_ne jc _ _).trans (Function.update_of_ne jv _ _))



open AntStatements.Ch9.RN (prefixNat prefixNat_succ)

def decodeCode (pc:ℕ):Program:=[
  .branch .eq (reg remaining) (imm 0) (pc+12),
  assign (reg value) limit,assign (imm 0) counter]++doubleCode (pc+3)++[
  .arithmetic .sub (reg pointer) (imm 1) (dst pointer),
  .arithmetic .sub (reg remaining) (imm 1) (dst remaining),
  assign (.indirect pointer) bit,
  .arithmetic .add (reg value) (reg bit) (dst value),jump pc]

def result (bits:ℕ→ℕ) (k v:ℕ):ℕ:=v*2^k+prefixNat bits k

theorem result_step (bits:ℕ→ℕ) (k v:ℕ):result bits (k+1) v=result bits k (2*v+bits k):=by
  simp only [result,pow_succ,prefixNat_succ];ring

theorem result_ge (bits:ℕ→ℕ) (k v:ℕ):v≤result bits k v:=by
  have h:(1:ℕ)≤2^k:=Nat.succ_le_of_lt (pow_pos (by decide) _)
  have:=Nat.mul_le_mul_left v h
  dsimp [result];omega

/-- Complete decoding with all input bits retained. The work is linear
in the decoded small parameter plus the number of encoded bits. -/
theorem decode_loop (P:Program) (pc base k v B:ℕ) (bits:ℕ→ℕ) (m:Memory)
    (loc:Placed P pc (decodeCode pc)) (above:259≤base)
    (fits:result bits k v≤B) (room:base+k≤B)
    (binary:∀i<k,bits i<2) (data:∀i<k,m (base+i)=(bits i:ℤ))
    (val:m value=(v:ℤ)) (ptr:m pointer=((base+k:ℕ):ℤ))
    (len:m remaining=(k:ℤ)) (safe:StoreBound B m):
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+12,z⟩ (4*(result bits k v-v)+9*k+1) B ∧
      z value=(result bits k v:ℤ) ∧ z pointer=(base:ℤ) ∧ z remaining=0 ∧
      (∀j,226≤j→z j=m j):=by
  have instr (j:Fin 12):P.getD (pc+j.val) .halt=(decodeCode pc).getD j.val .halt:=loc j.val j.isLt
  induction k generalizing v m with
  | zero =>
    have path:=branch_path (instr ⟨0,by decide⟩) (congrArg some len) (y:=0) rfl safe
    refine ⟨m,?_,?_,?_,len,fun _ _=>rfl⟩
    · simpa [comparison,result,prefixNat]using path
    · simpa [result,prefixNat]using val
    · simpa using ptr
  | succ k ih =>
    have out:result bits (k+1) v=result bits k (2*v+bits k):=result_step ..
    have vv:2*v+bits k≤B:=(result_ge bits k (2*v+bits k)).trans (out ▸ fits)
    have p0:BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B:=by
      simpa [comparison,show (k:ℤ)+1≠0 by omega]using branch_path (instr ⟨0,by decide⟩) (congrArg some len) (y:=0) rfl safe
    let a:=Function.update m limit (v:ℤ)
    have p1:BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,a⟩ 1 B:=assign_path (instr ⟨1,by decide⟩) (congrArg some val) safe (by change v≤B;omega)
    let b:=Function.update a counter 0
    have p2:BoundedPath P ⟨pc+2,a⟩ ⟨pc+3,b⟩ 1 B:=assign_path (instr ⟨2,by decide⟩) rfl (boundedPath_final p1) (by simp)
    have located:Placed P (pc+3) (doubleCode (pc+3)):=by
      intro j hj;change j<4 at hj;interval_cases j <;> first
        |exact instr ⟨3,by decide⟩|exact instr ⟨4,by decide⟩|exact instr ⟨5,by decide⟩|exact instr ⟨6,by decide⟩
    obtain ⟨u,dup,uv,uc,uf⟩:=double_loop P (pc+3) v 0 B b located (by omega) (by omega)
      (by simpa [b,a]using val) (by simp [b,a]) (by simp [b]) (boundedPath_final p2)
    have keep (j:ℕ) (jv:j≠value) (jc:j≠counter) (jl:j≠limit):u j=m j:=
      (uf j jv jc).trans ((Function.update_of_ne jc _ _).trans (Function.update_of_ne jl _ _))
    have up:u pointer=((base+k+1:ℕ):ℤ):=by simpa only [Nat.add_assoc]using (keep pointer (by decide) (by decide) (by decide)).trans ptr
    have ur:u remaining=((k+1:ℕ):ℤ):=(keep remaining (by decide) (by decide) (by decide)).trans len
    let c:=Function.update u pointer ((base+k:ℕ):ℤ)
    have p7:BoundedPath P ⟨pc+7,u⟩ ⟨pc+8,c⟩ 1 B:=registerWrite_path (instr ⟨7,by decide⟩)
      (congrArg some up) (y:=1) rfl (by simp [arithmetic]) rfl (by simpa only [Nat.add_assoc,Nat.reduceAdd]using boundedPath_final dup) (by change base+k≤B;omega)
    let d:=Function.update c remaining (k:ℤ)
    have cr:c remaining=((k+1:ℕ):ℤ):=(Function.update_of_ne (by decide:remaining≠pointer) _ _).trans ur
    have p8:BoundedPath P ⟨pc+8,c⟩ ⟨pc+9,d⟩ 1 B:=registerWrite_path (instr ⟨8,by decide⟩)
      (congrArg some cr) (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p7) (by change k≤B;omega)
    have dp:d pointer=((base+k:ℕ):ℤ):=by simp [d,c]
    have dm:d (base+k)=(bits k:ℤ):=by
      dsimp only [d,c]
      rw [Function.update_of_ne (by dsimp [remaining];omega),Function.update_of_ne (by dsimp [pointer];omega)]
      exact (keep _ (by dsimp [value];omega) (by dsimp [counter];omega) (by dsimp [limit];omega)).trans (data k (by omega))
    let e:=Function.update d bit (bits k:ℤ)
    have rd:ANTLocal.IntRAM.read d (.indirect pointer)=some (bits k:ℤ):=by simp only [ANTLocal.IntRAM.read,dp,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast,dm]
    have p9:BoundedPath P ⟨pc+9,d⟩ ⟨pc+10,e⟩ 1 B:=assign_path (instr ⟨9,by decide⟩) rd (boundedPath_final p8) (by change bits k≤B;omega)
    have ev:e value=((2*v:ℕ):ℤ):=by simpa [e,d,c]using uv
    let f:=Function.update e value ((2*v+bits k:ℕ):ℤ)
    have p10:BoundedPath P ⟨pc+10,e⟩ ⟨pc+11,f⟩ 1 B:=registerWrite_path (instr ⟨10,by decide⟩)
      (congrArg some ev) (congrArg some (Function.update_self bit (bits k:ℤ) d)) (by simp [arithmetic]) rfl (boundedPath_final p9) (by exact vv)
    have p11:BoundedPath P ⟨pc+11,f⟩ ⟨pc,f⟩ 1 B:=jump_path (instr ⟨11,by decide⟩) (boundedPath_final p10)
    have frame (j:ℕ) (hj:226≤j):f j=m j:=by
      dsimp only [f,e,d,c]
      rw [Function.update_of_ne (by dsimp [value];omega),Function.update_of_ne (by dsimp [bit];omega),Function.update_of_ne (by dsimp [remaining];omega),Function.update_of_ne (by dsimp [pointer];omega)]
      exact keep j (by dsimp [value];omega) (by dsimp [counter];omega) (by dsimp [limit];omega)
    obtain ⟨z,tail,zv,zp,zl,zf⟩:=ih (2*v+bits k) f (out ▸ fits) (by omega) (fun i hi=>binary i (by omega))
      (fun i hi=>(frame _ (by omega)).trans (data i (by omega))) (Function.update_self ..)
      (by simp [f,e,d,c]) (by simp [f,e,d]) (boundedPath_final p11)
    refine ⟨z,?_,by simpa only [out]using zv,zp,zl,fun j hj=>(zf j hj).trans (frame j hj)⟩
    have both:=boundedPath_trans p0 (boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans dup
      (boundedPath_trans p7 (boundedPath_trans p8 (boundedPath_trans p9 (boundedPath_trans p10 (boundedPath_trans p11 tail))))))))
    apply boundedPath_mono both
    rw [out]
    have large:=result_ge bits k (2*v+bits k)
    omega

end ANTLocal.Ch15.SEFUnaryDecode
end
