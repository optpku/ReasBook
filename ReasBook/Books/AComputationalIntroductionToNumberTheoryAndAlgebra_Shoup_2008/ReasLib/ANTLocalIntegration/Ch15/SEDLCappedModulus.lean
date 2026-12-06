/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLControl
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSWordIO
import Mathlib.Tactic

/-! Decode only the smaller of the (possibly enormous) subgroup order and
one more than the candidate bit width. All scalar intermediates stay small. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open CRT.BitRAM (NaturalWord bit)
open ANTLocal.Ch15.SEDLElim.Control

def capInit : List Cmd := [cp 245 246,offset 245 248 1,put 250 0]
def capHead (pc exit : ℕ) : Program :=
  [.branch .eq (reg 246) (imm 0) exit, .arithmetic .sub (reg 246) (imm 1) (dst 246),
   .arithmetic .add (reg 244) (reg 246) (dst 247),.arithmetic .mul (reg 250) (imm 2) (dst 249),
   .arithmetic .add (reg 249) (ind 247) (dst 250),.branch .le (reg 250) (reg 248) pc,
   assign (reg 248) 250,jump pc]
def capCode (pc : ℕ) : Program := tape capInit ++ capHead (pc+3) (pc+11)
abbrev CapFixed (i : ℕ) := i<246 ∨ 250 < i

private theorem bit_extend (q k L : ℕ) :
    min L (2*min L (q/2^(k+1))+(q/2^k)%2)=min L (q/2^k) := by
  have div : q/2^k = 2*(q/2^(k+1))+(q/2^k)%2 := by
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod (q/2^k) 2).symm
  omega

private structure AtCap (m : Memory) (base w k q : ℕ) : Prop where
  qPtr : m 244=(base:ℤ)
  kReg : m 246=(k:ℤ)
  lim : m 248=((w+1:ℕ):ℤ)
  acc : m 250=(min (w+1) (q/2^k):ℕ)
  input : NaturalWord m base w q

private theorem cap_from {P : Program} {pc exit base w q B : ℕ} (loc : Placed P pc (capHead pc exit))
    (big : 259≤base) (cap : base+w≤B) (room : 2*(w+1)+1≤B) (k : ℕ) (len : k≤w) (m : Memory)
    (ctx : AtCap m base w k q) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨exit,z⟩ (1+8*k) B ∧ z 250=(min (w+1) q:ℕ) ∧
      ∀ j, CapFixed j → z j=m j := by
  induction k generalizing m with
  | zero =>
    have branch := branch_path (loc 0 (by change 0<8; decide)) (congrArg some ctx.kReg)
      (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe
    exact ⟨m,by simpa [comparison] using branch,by simpa using ctx.acc,fun _ _ => rfl⟩
  | succ k ih =>
    let av := min (w+1) (q/2^(k+1))
    let dig := (q/2^k)%2
    let new := 2*av+dig
    have digit : dig≤1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have avb : av≤w+1 := min_le_left ..
    have bnd : new≤B := by dsimp [new]; omega
    let a := Function.update m 246 (k:ℤ)
    let b := Function.update a 247 ((base+k:ℕ):ℤ)
    let c := Function.update b 249 ((2*av:ℕ):ℤ)
    let d := Function.update c 250 (new:ℤ)
    have go : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
      simpa [comparison,show (k:ℤ)+1≠0 by omega] using branch_path (loc 0 (by change 0<8; decide)) (congrArg some ctx.kReg)
        (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe
    have dec : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,a⟩ 1 B :=
      registerWrite_path (loc 1 (by change 1<8; decide)) (congrArg some ctx.kReg)
        (rfl : ANTLocal.IntRAM.read m (imm 1)=some 1) (by simp [arithmetic]) rfl safe (by change k≤B; omega)
    have addr : BoundedPath P ⟨pc+2,a⟩ ⟨pc+3,b⟩ 1 B :=
      registerWrite_path (loc 2 (by change 2<8; decide)) (congrArg some ((Function.update_of_ne (by decide : (244:ℕ)≠246) _ _).trans ctx.qPtr))
        (congrArg some (Function.update_self ..)) (by simp [arithmetic]) rfl (boundedPath_final dec)
        (by change base+k≤B; omega)
    have acc : b 250=(av:ℤ) := by simpa [b,a,av] using ctx.acc
    have double : BoundedPath P ⟨pc+3,b⟩ ⟨pc+4,c⟩ 1 B :=
      registerWrite_path (loc 3 (by change 3<8; decide)) (congrArg some acc) (rfl : ANTLocal.IntRAM.read b (imm 2)=some 2)
        (by simp [arithmetic,mul_comm]) rfl (boundedPath_final addr) (by change 2*av≤B; omega)
    have ptr : c 247=((base+k:ℕ):ℤ) := by simp [c,b]
    have get : c (base+k)=(dig:ℤ) := by
      simp only [c,b,a,Function.update_of_ne (by omega : base+k≠249),Function.update_of_ne (by omega : base+k≠247),
        Function.update_of_ne (by omega : base+k≠246)]
      exact ctx.input.digits k (by omega)
    have add : BoundedPath P ⟨pc+4,c⟩ ⟨pc+5,d⟩ 1 B :=
      registerWrite_path (loc 4 (by change 4<8; decide)) (congrArg some (Function.update_self ..))
        ((indirect_read ptr).trans (congrArg some get)) (by simp [arithmetic,new]) rfl
        (boundedPath_final double) (by change new≤B; exact bnd)
    have keeps (j : ℕ) (fixed : CapFixed j) : d j=m j := by
      unfold CapFixed at fixed
      simp [d,c,b,a,Function.update_of_ne (by omega : j≠250),Function.update_of_ne (by omega : j≠249),
        Function.update_of_ne (by omega : j≠247),Function.update_of_ne (by omega : j≠246)]
    have lim : d 248=((w+1 : ℕ):ℤ) := by simpa [d,c,b,a] using ctx.lim
    have branch := branch_path (loc 5 (by change 5<8; decide))
      (congrArg some (show d 250=(new:ℤ) from Function.update_self ..)) (congrArg some lim) (boundedPath_final add)
    have step : ∃ f, BoundedPath P ⟨pc+5,d⟩ ⟨pc,f⟩ 3 B ∧ f 250=(min (w+1) new : ℕ) ∧
        ∀ j, j≠250 → f j=d j := by
      by_cases below : new≤w+1
      · have bz : (new:ℤ) ≤ (w:ℤ)+1 := by exact_mod_cast below
        have short : BoundedPath P ⟨pc+5,d⟩ ⟨pc,d⟩ 1 B := by simpa [comparison,bz] using branch
        exact ⟨d,boundedPath_mono short (by decide),by simp [d,min_eq_right below],fun _ _=>rfl⟩
      · have bz : ¬ (new:ℤ) ≤ (w:ℤ)+1 := by exact_mod_cast below
        let f := Function.update d 250 ((w+1:ℕ):ℤ)
        have take : BoundedPath P ⟨pc+5,d⟩ ⟨pc+6,d⟩ 1 B := by simpa [comparison,bz,Nat.add_assoc] using branch
        have save : BoundedPath P ⟨pc+6,d⟩ ⟨pc+7,f⟩ 1 B :=
          assign_path (loc 6 (by change 6<8; decide)) (congrArg some lim) (boundedPath_final take) (by change w+1≤B; omega)
        have back := jump_path (loc 7 (by change 7<8; decide)) (boundedPath_final save)
        exact ⟨f,boundedPath_trans take (boundedPath_trans save back),by simp [f,min_eq_left (by omega : w+1≤new)],
          fun j h=>Function.update_of_ne h _ _⟩
    obtain ⟨f,wrap,value,same⟩ := step
    have stable (j : ℕ) (fixed : CapFixed j) : f j=m j :=
      (same j (by unfold CapFixed at fixed; omega)).trans (keeps j fixed)
    have cfg : AtCap f base w k q :=
      ⟨(stable 244 (by decide)).trans ctx.qPtr,by rw [same _ (by decide)]; simp [d,c,b,a],
        (same _ (by decide)).trans lim,by simpa only [new,av,dig,bit_extend] using value,
        ctx.input.transport (fun j hj => stable _ (.inr (by omega)))⟩
    obtain ⟨last,rest,out,frame⟩ := ih (by omega) f cfg (boundedPath_final wrap)
    have joined := boundedPath_trans go (boundedPath_trans dec (boundedPath_trans addr (boundedPath_trans double
      (boundedPath_trans add (boundedPath_trans wrap rest)))))
    exact ⟨last,boundedPath_mono joined (by omega),out,fun j h=>(frame j h).trans (stable j h)⟩

theorem cap_run {P : Program} {pc base w q B : ℕ} (m : Memory) (loc : Placed P pc (capCode pc))
    (qPtr : m 244=(base:ℤ)) (width : m 245=(w:ℤ)) (word : NaturalWord m base w q)
    (big : 259≤base) (cap : base+w≤B) (room : 2*(w+1)+1≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+11,z⟩ (4+8*w) B ∧ z 250=(min (w+1) q:ℕ) ∧
      ∀ j, CapFixed j → z j=m j := by
  have split := placed_append (xs:=tape capInit) loc
  let a := eval capInit m
  have fit : Fits B capInit m := by
    simp [capInit,Fits,Cmd.apply,Cmd.value,cp,offset,put,Arg.read,Op.apply,width]
    change w≤B ∧ w+1≤B
    omega
  have init := execute P pc B m capInit split.1 fit safe
  have same (j : ℕ) (h : CapFixed j) : a j=m j := by
    apply ANTLocal.Ch15.SEDLElim.Control.frame
    intro c mem
    simp only [capInit,List.mem_cons,List.not_mem_nil,or_false] at mem
    unfold CapFixed at h
    rcases mem with rfl|rfl|rfl <;> simp [cp,offset,put] <;> omega
  have cfg : AtCap a base w w q := by
    refine ⟨(same _ (by decide)).trans qPtr,?_,?_,?_,word.transport (fun j _=>same _ (.inr (by omega)))⟩
    all_goals simp [a,capInit,eval,Cmd.apply,Cmd.value,cp,offset,put,Arg.read,Op.apply,width,Nat.div_eq_of_lt word.fits]
  obtain ⟨z,path,val,frame⟩ := cap_from split.2 big cap room w le_rfl a cfg (boundedPath_final init)
  exact ⟨z,boundedPath_mono (boundedPath_trans init path) (by change 3+(1+8*w)≤4+8*w; omega),val,
    fun j h => (frame j h).trans (same j h)⟩

end ANTLocal.Ch15.SEDLRowPack
