/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ComposeBanks
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.GaussianMachine

def packRecord : List NatCommand := [.store 12 3,.constant 10 0]
def packNext : List NatCommand := [.add 4 4 8,.add 12 12 7,.sub 11 11 7]
def packRowsCode (e : ℕ) : Program :=
  [det (.branchNatEq 11 6 (e+21) (e+1))] ++
  (controlCode [.add 3 5 6] ++ (deterministic (b1ScanWidthCode (e+2) (e+8) (e+9)) ++
  (controlCode [.constant 3 1] ++ (controlCode packRecord ++
  (deterministic (b1MoveRowCode (e+11) (e+17)) ++ (controlCode packNext ++ [det (.jump e)]))))))

structure PackAt {F : Type*} (s : State F) (e src dst d stride stage count : ℕ) : Prop where
  pc : s.pc=e
  live : s.status=.running
  outPtr : s.naturals 1=dst
  source : s.naturals 4=src
  width : s.naturals 5=d
  zero : s.naturals 6=0
  one : s.naturals 7=1
  strideReg : s.naturals 8=stride
  remaining : s.naturals 11=count
  staged : s.naturals 12=stage

private theorem run_iter {F : Type*} [Field F] (P : FieldRAM.Program) (I : FieldRAM.Input F) (t k : ℕ) :
    FieldRAM.run P I (t+k)=(FieldRAM.step P)^[k] (FieldRAM.run P I t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',←ih,←FieldRAM.run,Nat.add_succ]

private theorem fetchSix (P : Program) (e : ℕ) (code : FieldRAM.Program)
    (loc : Placed P e (deterministic code)) (len : code.length=6) (j) (hj : j < 6) :
    (RandomFieldRAM.deterministicCode P)[e+j]?=code[j]? := by
  have lt : j < code.length := by omega
  rw [List.getElem?_eq_getElem lt]
  exact det_fetch (placed_det loc (List.getElem?_eq_getElem lt))

/-- Scan the actual degree and forward-copy one coefficient prefix in place. Zero
polynomials emit one zero coefficient. The emitted width is staged in natural memory. -/
theorem pack_row_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src dst d stride stage n : ℕ) (f : F[X]) (s : State F)
    (loc : Placed P e (packRowsCode e)) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : PackAt s e src dst d stride stage (n+1)) (small : f.natDegree < d)
    (values : ∀ i < d, s.fields (src+i)=f.coeff i)
    (apart : dst+d ≤ src) (cap : src+d ≤ s.fieldSpace) (high : 20 ≤ stage) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             PackAt z e (src+stride) (dst+(f.natDegree+1)) d stride (stage+1) n ∧
             z.naturals stage=f.natDegree+1 ∧
             (∀ i, 20 ≤ i → i ≠ stage → z.naturals i=s.naturals i) ∧
             (∀ j < f.natDegree+1,z.fields (dst+j)=f.coeff j) ∧
             (∀ j,j < dst ∨ dst+(f.natDegree+1) ≤ j → z.fields j=s.fields j) ∧
             z.fieldOps ≤ s.fieldOps+d ∧ z.fieldSpace=s.fieldSpace := by
  classical
  let raw := RandomFieldRAM.deterministicCode P
  obtain ⟨cond,rest⟩ := placed_append loc
  obtain ⟨head,rest⟩ := placed_append rest
  obtain ⟨scan,rest⟩ := placed_append rest
  obtain ⟨zset,rest⟩ := placed_append rest
  obtain ⟨recLoc,rest⟩ := placed_append rest
  obtain ⟨copy,rest⟩ := placed_append rest
  obtain ⟨tail,back⟩ := placed_append rest
  have test := eq_branch_run P s (show P[e]?=some (det (.branchNatEq 11 6 (e+21) (e+1))) from cond 0 (by simp))
    st.pc st.live
  rw [if_neg (by rw [st.remaining,st.zero]; omega)] at test
  let a := controlState [.add 3 5 6] {s with pc:=e+1}
  have pre := control_run P (e+1) [.add 3 5 6] {s with pc:=e+1} head rfl st.live
  have entryA : FieldRAM.run raw I (t+2)=a := RadicalProduct.advance_path I (test.trans pre) entry
  let w := if f=0 then 0 else f.natDegree+1
  let k := 6*(d-w)+(if w=0 then 1 else 4)
  let b := (FieldRAM.step raw)^[k] a
  have bound : w ≤ d := by dsimp only [w]; split <;> omega
  have above (i) (lo : w ≤ i) (hi : i < d) : a.fields (src+i)=0 := by
    change s.fields (src+i)=0
    rw [values i hi]
    by_cases hz : f=0
    · simp [hz]
    · rw [show w=f.natDegree+1 from if_neg hz] at lo
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have nonzero (pos : 0 < w) : a.fields (src+(w-1)) ≠ 0 := by
    have ne : f ≠ 0 := by intro z; simp [w,z] at pos
    have width : w=f.natDegree+1 := if_neg ne
    change s.fields (src+(w-1)) ≠ 0
    rw [width,Nat.add_sub_cancel, values _ small,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ne
  obtain ⟨bpc,blive,bwidth,bregs,bfields,bspace,bops⟩ :=
    b1ScanWidth_executes raw (e+2) (e+8) (e+9) src d w a
      (fetchSix P _ _ scan rfl) (by rfl) st.live
      (by change s.naturals 5+s.naturals 6=d; rw [st.width,st.zero,Nat.add_zero]) st.source st.zero st.one
      bound cap above nonzero
  change b.pc = (if w=0 then e+8 else e+9) at bpc
  have timingB : FieldRAM.run raw I ((t+2)+k)=b := by rw [run_iter,entryA]
  have bn (i) (x : i ≠ 3) (y : i ≠ 9) : b.naturals i=s.naturals i :=
    (bregs i x y).trans (by simp [a,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,x])
  have normalized : ∃ skip c, DetPath P b c skip ∧ c.pc=e+9 ∧ c.status=.running ∧
      c.naturals 3=f.natDegree+1 ∧ (∀ i,i ≠ 3 → c.naturals i=b.naturals i) ∧
      c.fields=b.fields ∧ c.fieldOps=b.fieldOps ∧ c.fieldSpace=b.fieldSpace := by
    by_cases z : f=0
    · have wz : w=0 := if_pos z
      let c := controlState [.constant 3 1] b
      have pz : b.pc=e+8 := by simpa only [wz,if_true] using bpc
      have pc := control_run P (e+8) [.constant 3 1] b zset pz blive
      refine ⟨1,c,pc,?_,blive,?_,?_,rfl,rfl,rfl⟩
      · change b.pc+1=e+9; omega
      · simp [c,controlState,NatCommand.apply,NatCommand.effect,z]
      · intro i hi; simp [c,controlState,NatCommand.apply,NatCommand.effect, Function.update_of_ne,hi]
    · have wz : w=f.natDegree+1 := if_neg z
      refine ⟨0,b,.nil b,?_,blive,bwidth.trans wz,fun _ _ => rfl,rfl,rfl,rfl⟩
      simpa only [if_neg (show w ≠ 0 by omega)] using bpc
  obtain ⟨sn,c,pn,pcC,liveC,cwidth,cn,cf,co,cs⟩ := normalized
  have cnat (i) (i3 : i ≠ 3) (i9 : i ≠ 9) : c.naturals i=s.naturals i :=
    (cn i i3).trans (bn i i3 i9)
  let u := controlState packRecord c
  have stageC : c.naturals 12=stage := (cnat _ (by decide) (by decide)).trans st.staged
  have pp : DetPath P c u 2 := control_run P _ packRecord c recLoc pcC liveC
  have un (i) (ix : i ≠ 10) (iy : i ≠ stage) : u.naturals i=c.naturals i := by
    simp [u,packRecord,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,ix,iy,stageC]
  have uw : u.naturals stage=f.natDegree+1 := by
    simp [u,packRecord,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      show stage ≠ 10 by omega,stageC,cwidth]
  have un' (i) (i3 : i ≠ 3) (i9 : i ≠ 9) (ix : i ≠ 10) (iy : i ≠ stage) :
      u.naturals i=s.naturals i := (un i ix iy).trans (cnat i i3 i9)
  have uf : u.fields=s.fields := cf.trans bfields
  have usp : u.fieldSpace=s.fieldSpace := cs.trans bspace
  let size := f.natDegree+1
  let inner := 6*size+1
  let v := (FieldRAM.step raw)^[inner] u
  have select : u.naturals 3=size := (un _ (by decide) (by omega)).trans cwidth
  obtain ⟨vpc,liveV,vout,nv,packed,vframe,vspace,vops⟩ :=
    b1MoveRow_executes raw (e+11) (e+17) src dst size 0 size u (fetchSix P _ _ copy rfl)
      (by change c.pc+1+1=e+11; omega) liveC
      (by simpa only [Nat.add_zero] using (un' _ (by decide) (by decide) (by decide) (by omega)).trans st.outPtr)
      select ((un' _ (by decide) (by decide) (by decide) (by omega)).trans st.source)
      ((un' _ (by decide) (by decide) (by decide) (by omega)).trans st.one)
      (by simp [u,packRecord,controlState,NatCommand.apply,NatCommand.effect]) (by omega)
      (by dsimp only [size]; omega) (by rw [usp]; dsimp only [size]; omega)
  let tt := ((t+2)+k)+(sn+2)
  have hereU : FieldRAM.run raw I tt=u := RadicalProduct.advance_path I (pn.trans pp) timingB
  have hereV : FieldRAM.run raw I (tt+inner)=v := by rw [run_iter,hereU]
  change v.pc=e+17 at vpc
  change v.status=.running at liveV
  let y := controlState packNext v
  have advance : DetPath P v y 3 := control_run P _ packNext v tail vpc liveV
  have yp : y.pc=e+20 := by simp [y,packNext,controlState,NatCommand.apply,vpc,Nat.add_assoc]
  have jump := jump_run P y (show P[e+20]?=some (det (.jump e)) from back 0 (by simp)) yp liveV
  have final := RadicalProduct.advance_path I (advance.trans jump) (t:=tt+inner) hereV
  have vn (i) (a1 : i ≠ 1) (a3 : i ≠ 3) (a9 : i ≠ 9) (a10 : i ≠ 10) (ast : i ≠ stage) :
      v.naturals i=s.naturals i := (nv i a1 a9 a10).trans (un' i a3 a9 a10 ast)
  have v4 := (vn 4 (by decide) (by decide) (by decide) (by decide) (by omega)).trans st.source
  have v5 := (vn 5 (by decide) (by decide) (by decide) (by decide) (by omega)).trans st.width
  have v6 := (vn 6 (by decide) (by decide) (by decide) (by decide) (by omega)).trans st.zero
  have v7 := (vn 7 (by decide) (by decide) (by decide) (by decide) (by omega)).trans st.one
  have v8 := (vn 8 (by decide) (by decide) (by decide) (by decide) (by omega)).trans st.strideReg
  have v11 := (vn 11 (by decide) (by decide) (by decide) (by decide) (by omega)).trans st.remaining
  have v12 := (vn 12 (by decide) (by decide) (by decide) (by decide) (by omega)).trans st.staged
  have v1 : v.naturals 1=dst+size := vout
  have yKeep (i) (lo : 20 ≤ i) : y.naturals i=v.naturals i := by
    simp [y,packNext,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      show i ≠ 4 by omega,show i ≠ 12 by omega,show i ≠ 11 by omega]
  refine ⟨2+k+(sn+2)+inner+(3+1),?_⟩
  dsimp only
  rw [show t+(2+k+(sn+2)+inner+(3+1))=tt+inner+(3+1) by dsimp only [tt]; omega,final]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp [y,packNext,controlState,NatCommand.apply,NatCommand.effect,v1,v4,v5,v6,v7,v8,v11,v12,
      liveV,size]
  · change y.naturals stage=_
    rw [yKeep stage high]
    exact (nv stage (by omega) (by omega) (by omega)).trans uw
  · intro i lo ne
    exact (yKeep i lo).trans (vn i (by omega) (by omega) (by omega) (by omega) ne)
  · intro j hj
    exact (packed j (by omega) hj).trans (by rw [uf]; exact values j (by omega))
  · intro j span
    exact (vframe j (by omega)).trans (by rw [uf])
  · change v.fieldOps ≤ _
    change v.fieldOps=u.fieldOps at vops
    rw [vops]; change c.fieldOps ≤ _; rw [co]
    exact bops
  · exact vspace.trans usp

end ANTLocal.Ch20.FastFactor
end
