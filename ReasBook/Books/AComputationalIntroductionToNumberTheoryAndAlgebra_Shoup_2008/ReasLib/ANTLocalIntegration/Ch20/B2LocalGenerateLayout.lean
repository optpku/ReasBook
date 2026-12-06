/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisInput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisSum
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.LocalGenerate
open Polynomial ANTLocal.Computation EDFMachine Machine

noncomputable def input {F : Type*} [Field F] {r : ℕ} (ell : ℕ)
    (g : Fin r → F[X]) (c : Fin r → F) : FieldRAM.Input F :=
  let data := polynomialInput [r,ell] (List.ofFn g)
  ⟨data.naturals,List.ofFn c ++ data.fields⟩

/-- Widths overlapping the fixed control registers are saved above the entire input header.
The first register keeps the rank until the vault address is available. -/
def anchor (r ell : ℕ) := 1024*(ell+r)
/-- The accumulator starts above the scalar vector and all dense coefficient rows. -/
def bank (r ell : ℕ) := r + r*ell + ell
def widthAddr (a i : ℕ) := if i < 320 then a + (i+2) else i+2

abbrev cutoff := 212
abbrev vault := 213
abbrev ellReg := 214
abbrev rankReg := 215
abbrev bankReg := 216
abbrev addrReg := 217

def doublePtr := NatCommand.add 1 1 1
def widen : List NatCommand := [.add 1 1 0] ++ List.replicate 10 doublePtr
def startSave : List NatCommand := [.store 1 0,.constant 0 1,.add 1 1 0]
def saveOne (j : ℕ) : List NatCommand := [.add 1 1 0,.store 1 j]
def saveLow (j n : ℕ) := (List.range' j n).flatMap saveOne
def recover : List NatCommand :=
  [.constant 2 321, .sub vault 1 2, .load rankReg vault, .constant 2 1024,
   .div ellReg vault 2, .sub ellReg ellReg rankReg, .constant ctlZero 0, .constant ctlOne 1,
   .mul bankReg rankReg ellReg, .add bankReg bankReg rankReg, .add bankReg bankReg ellReg,
   .add scalarTempReg bankReg ellReg, .constant rowIndex 0,.constant drawPtr 0,
   .copy rowDataPtr rankReg,.constant cutoff 320]
def boot := widen ++ startSave ++ saveLow 2 320 ++ recover

private theorem double_ok {F : Type*} (s : State F) (n : ℕ) :
    let z := controlState (List.replicate n doublePtr) s
    z.naturals 1=2^n*s.naturals 1 ∧ ∀ j, j≠1 → z.naturals j=s.naturals j := by
  induction n generalizing s with
  | zero => simp [controlState]
  | succ n ih =>
    let m := doublePtr.apply s
    obtain ⟨value,keep⟩ := ih m
    simp only [List.replicate_succ,controlState,List.foldl_cons]
    refine ⟨?_,?_⟩
    · change (controlState (List.replicate n doublePtr) m).naturals 1=_
      rw [value,pow_succ]
      simp [m,doublePtr,NatCommand.apply,NatCommand.effect]
      ring
    · intro j hj
      change (controlState (List.replicate n doublePtr) m).naturals j=_
      rw [keep _ hj]
      simp [m,doublePtr,NatCommand.apply,NatCommand.effect,hj]

private theorem saveLow_ok {F : Type*} (s : State F) (cur src n : ℕ)
    (one : s.naturals 0=1) (ptr : s.naturals 1=cur) (lo : 2≤src) (hi : src+n≤cur) :
    let z := controlState (saveLow src n) s
    z.naturals 1=cur+n ∧
    (∀ i<n, z.naturals (cur+i+1)=s.naturals (src+i)) ∧
    ∀ j, j≠1 → (j≤cur ∨ cur+n<j) → z.naturals j=s.naturals j := by
  induction n generalizing s src cur with
  | zero => exact ⟨ptr,by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    let m := controlState (saveOne src) s
    have keep (j : ℕ) (ne : j≠1) (out : j≠cur+1) : m.naturals j=s.naturals j := by
      simp [m,controlState,saveOne,NatCommand.apply,NatCommand.effect,one,ptr,ne,out]
    have written : m.naturals (cur+1)=s.naturals src := by
      simp (disch:=omega) [m,controlState,saveOne,NatCommand.apply,NatCommand.effect,one,ptr]
    have ptr' : m.naturals 1=cur+1 := by
      simp (disch:=omega) [m,controlState,saveOne,NatCommand.apply,NatCommand.effect,one,ptr]
    obtain ⟨endPtr,values,frame⟩ := ih m (cur+1) (src+1) ((keep 0 (by decide) (by omega)).trans one)
      ptr' (by omega) (by omega)
    have eq : controlState (saveLow src (n+1)) s=controlState (saveLow (src+1) n) m := by
      simp [m,saveLow,List.range'_succ,controlState,List.foldl_append]
    rw [eq]
    refine ⟨by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using endPtr,?_,?_⟩
    · intro i hi'
      cases i with
      | zero => simpa using (frame (cur+1) (by omega) (.inl le_rfl)).trans written
      | succ k =>
        rw [show cur+(k+1)+1=cur+1+k+1 by omega,values k (by omega),keep _ (by omega) (by omega)]
        congr 1
        omega
    · intro j ne out
      exact (frame j ne (by omega)).trans (keep _ ne (by omega))

structure Layout {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X]) (s : State F) : Prop where
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1
  width : s.naturals ellReg=ell
  rank : s.naturals rankReg=r
  base : s.naturals bankReg=bank r ell
  temp : s.naturals scalarTempReg=bank r ell+ell
  anchorAt : s.naturals vault=anchor r ell
  cutoffAt : s.naturals cutoff=320
  widths : ∀ i<r, s.naturals (widthAddr (anchor r ell) i)=rowWidth g i

theorem original_width {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F)
    (i : ℕ) (_hi : i<r) : (FieldRAM.initial (input ell g c)).naturals (i+2)=rowWidth g i := by
  change ([r,ell]++(List.ofFn g).map (fun p => p.natDegree+1))[i+2]?.getD 0=_
  rw [List.getElem?_append_right (by simp),show ([r,ell] : List ℕ).length=2 from rfl,
    Nat.add_sub_cancel,List.getElem?_map]
  rfl

set_option maxHeartbeats 1000000 in
private theorem recover_ok {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X])
    (a : ℕ) (ha : a=anchor r ell) (high : 1024+r≤a)
    (m : State F) (mp' : m.naturals 1=a+321) (mr : m.naturals a=r)
    (div : a/1024=ell+r) (lens : ∀ i<r, m.naturals (widthAddr a i)=rowWidth g i) :
    let z := controlState recover m
    Layout ell g z ∧ z.naturals rowIndex=0 ∧ z.naturals drawPtr=0 ∧ z.naturals rowDataPtr=r := by
  let z := controlState recover m
  change Layout ell g z ∧ _
  have low (j : ℕ) (hj : 322≤j) : z.naturals j=m.naturals j := by
    simp (disch:=omega) [z,recover,controlState,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      Function.update_of_ne,ctlZero,ctlOne,ellReg,rankReg,bankReg,scalarTempReg,vault,cutoff,rowIndex,drawPtr,rowDataPtr]
  have clean (i : ℕ) : 322≤widthAddr a i := by unfold widthAddr; split <;> omega
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,fun i hi => ha ▸ (low _ (clean i)).trans (lens i hi)⟩,?_,?_,?_⟩
  all_goals
    simp (disch:=omega) [z,recover,controlState,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      mp',mr,div,bank,Function.update_of_ne,ctlZero,ctlOne,ellReg,rankReg,bankReg,scalarTempReg,vault,cutoff,rowIndex,drawPtr,rowDataPtr] <;> first | exact ha | omega

attribute [local irreducible] saveLow
set_option maxHeartbeats 1250000 in
set_option maxRecDepth 8192 in
theorem boot_ok {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F)
    (pos : 0<ell) :
    let z := controlState boot (FieldRAM.initial (input ell g c))
    Layout ell g z ∧ z.naturals rowIndex=0 ∧ z.naturals drawPtr=0 ∧ z.naturals rowDataPtr=r := by
  let s := FieldRAM.initial (input ell g c)
  let a := anchor r ell
  let pre := controlState widen s
  let v := controlState startSave pre
  let m := controlState (saveLow 2 320) v
  let z := controlState recover m
  have high : 1024+r≤a := by dsimp [a,anchor]; omega
  have head : pre.naturals 1=a ∧ ∀ j, j≠1 → pre.naturals j=s.naturals j := by
    have d := double_ok (controlState [.add 1 1 0] s) 10
    have hpre : pre = controlState (List.replicate 10 doublePtr) (controlState [.add 1 1 0] s) := by simp only [pre,widen,controlState,List.foldl_append]
    rw [hpre]
    refine ⟨?_,?_⟩
    · rw [d.1]
      rfl
    · intro j hj
      rw [d.2 j hj]
      simp [controlState,NatCommand.apply,NatCommand.effect,hj]
  have r0 : pre.naturals 0=r := head.2 0 (by decide)
  have vp : v.naturals 1=a+1 := by
    simp (disch:=omega) [v,startSave,controlState,NatCommand.apply,NatCommand.effect,head.1]
  have vone : v.naturals 0=1 := by
    simp [v,startSave,controlState,NatCommand.apply,NatCommand.effect]
  have vr : v.naturals a=r := by
    simp (disch:=omega) [v,startSave,controlState,NatCommand.apply,NatCommand.effect,head.1,r0]
  have vkeep (j : ℕ) (h0 : 2≤j) (ha : j<a) : v.naturals j=s.naturals j := by
    simp (disch:=omega) [v,startSave,controlState,NatCommand.apply,NatCommand.effect,head.1,head.2,Function.update_of_ne]
  obtain ⟨mp,mvals,mkeep⟩ := saveLow_ok v (a+1) 2 320 vone vp (by decide) (by omega)
  have mp' : m.naturals 1=a+321 := by simpa [m,Nat.add_assoc] using mp
  have mr : m.naturals a=r := (mkeep _ (by omega) (.inl (by omega))).trans vr
  have lens (i : ℕ) (hi : i<r) : m.naturals (widthAddr a i)=rowWidth g i := by
    have src := original_width ell g c i hi
    by_cases small : i<320
    · rw [widthAddr,if_pos small,show a+(i+2)=a+1+i+1 by omega,mvals i small,vkeep _ (by omega) (by omega)]
      simpa only [Nat.add_comm 2 i] using src
    · rw [widthAddr,if_neg small,mkeep _ (by omega) (.inl (by omega)),vkeep _ (by omega) (by omega)]
      exact src
  have div : a/1024=ell+r := by simp [a,anchor]
  have preZ : controlState boot s=z := by simp only [boot,z,m,v,pre,controlState,List.foldl_append]
  change Layout ell g (controlState boot s) ∧ _
  rw [preZ]
  exact recover_ok ell g a rfl high m mp' mr div lens
end ANTLocal.Ch20.Berlekamp.LocalGenerate
