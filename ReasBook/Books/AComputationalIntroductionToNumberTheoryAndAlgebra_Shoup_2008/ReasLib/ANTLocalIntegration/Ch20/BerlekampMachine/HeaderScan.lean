/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.HeaderSave

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def scanIndex : List NatCommand := [.add 5 3 9]
def scanSaved : List NatCommand := [.sub 5 5 0,.add 5 5 2]
def scanRecord : List NatCommand :=
  [.load 7 5,.constant 6 32,.add 6 6 2,.add 6 6 3,.store 6 7,.add 4 4 7,.add 3 3 0]

def headerScanCode (entry : ℕ) : Program :=
  [det (.branchNatEq 3 1 (entry+13) (entry+1))] ++
    (controlCode scanIndex ++
      ([det (.branchNatLt 5 8 (entry+3) (entry+5))] ++
        (controlCode scanSaved ++ (controlCode scanRecord ++ [det (.jump entry)]))))

theorem headerScanCode_length (entry : ℕ) : (headerScanCode entry).length=13 := rfl

structure HeaderScanAt {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X])
    (s : State F) (entry w q i : ℕ) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  one : s.naturals 0=1
  count : s.naturals 1=r
  anchor : s.naturals 2=headerAnchor w r
  index : s.naturals 3=i
  accum : s.naturals 4=rowOffset g w i
  cutoff : s.naturals 8=10
  shift : s.naturals 9=3
  card : s.naturals (headerAnchor w r)=q
  original : ∀ j < r, s.naturals (sourceWidthRegister w r j)=rowWidth g j
  written : ∀ j < i, s.naturals (archivedWidthBase w r+j)=rowWidth g j

private theorem header_sites {P : Program} {e : ℕ} (loc : Placed P e (headerScanCode e)) :
    P[e]?=some (det (.branchNatEq 3 1 (e+13) (e+1))) ∧
    Placed P (e+1) (controlCode scanIndex) ∧
    P[e+2]?=some (det (.branchNatLt 5 8 (e+3) (e+5))) ∧
    Placed P (e+3) (controlCode scanSaved) ∧
    Placed P (e+5) (controlCode scanRecord) ∧
    P[e+12]?=some (det (.jump e)) := by
  have stop := loc 0 (by rw [headerScanCode_length]; decide)
  have saved := loc 2 (by rw [headerScanCode_length]; decide)
  have jump := loc 12 (by rw [headerScanCode_length]; decide)
  change P[e+0]?=some (det (.branchNatEq 3 1 (e+13) (e+1))) at stop
  change P[e+2]?=some (det (.branchNatLt 5 8 (e+3) (e+5))) at saved
  change P[e+12]?=some (det (.jump e)) at jump
  unfold headerScanCode at loc
  obtain ⟨_,xs⟩ := placed_append loc
  obtain ⟨a,xs⟩ := placed_append xs
  obtain ⟨_,xs⟩ := placed_append xs
  obtain ⟨b,xs⟩ := placed_append xs
  obtain ⟨c,_⟩ := placed_append xs
  exact ⟨by simpa only [Nat.add_zero] using stop,a,saved,b,c,jump⟩

private theorem source_below_archive (w r i : ℕ) (wpos : 0 < w) (small : i < r) :
    10 ≤ sourceWidthRegister w r i ∧ sourceWidthRegister w r i < archivedWidthBase w r := by
  unfold sourceWidthRegister headerAnchor
  dsimp only [archivedWidthBase]
  split <;> omega

private theorem scan_select {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X])
    (P : Program) (e w q i : ℕ) (s : State F) (loc : Placed P e (headerScanCode e))
    (atStep : HeaderScanAt g s e w q i) (iSmall : i < r) :
    ∃ z ticks, DetPath P s z ticks ∧ z.pc=e+5 ∧ z.status=.running ∧
      z.naturals 5=sourceWidthRegister w r i ∧
      (∀ v, v ≠ 5 → z.naturals v=s.naturals v) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨active,get,gate,amend,_,_⟩ := header_sites loc
  let a : State F := {s with pc:=e+1}
  let b := controlState scanIndex a
  have walk : DetPath P s a 1 := by
    apply DetPath.one (by simpa only [atStep.pc] using active)
    have ne : i ≠ r := by omega
    simp [FieldRAM.step,atStep.live,atStep.pc,det_fetch active,atStep.index,atStep.count,ne,a]
  have calcPtr : DetPath P a b 1 := control_run P _ _ _ get rfl atStep.live
  have bPC : b.pc=e+2 := rfl
  have bLive : b.status=.running := atStep.live
  have ptr : b.naturals 5=i+3 := by
    simp [b,a,controlState,scanIndex,NatCommand.apply,NatCommand.effect,atStep.index,atStep.shift]
  have bKeep (v : ℕ) (ne : v ≠ 5) : b.naturals v=s.naturals v := by
    simp [b,a,controlState,scanIndex,NatCommand.apply,NatCommand.effect,ne,Function.update_of_ne]
  by_cases tiny : i < 7
  · let mid : State F := {b with pc:=e+3}
    let z := controlState scanSaved mid
    have yes : i+3 < 10 := by omega
    have test : DetPath P b mid 1 := by
      apply DetPath.one (by simpa only [bPC] using gate)
      simp [FieldRAM.step,bLive,bPC,det_fetch gate,ptr,bKeep 8 (by decide),atStep.cutoff,yes,mid]
    have now : DetPath P mid z 2 := control_run P _ _ _ amend rfl bLive
    have result : z.naturals 5=sourceWidthRegister w r i := by
      have B := bKeep 2 (by decide)
      have one := bKeep 0 (by decide)
      simp [z,mid,controlState,scanSaved,NatCommand.apply,NatCommand.effect,ptr,B,one,
        atStep.one,atStep.anchor,sourceWidthRegister,tiny]
      omega
    refine ⟨z,5,walk.trans (calcPtr.trans (test.trans now)),rfl,bLive,result,?_,rfl,rfl,rfl⟩
    intro j neq
    simpa [z,mid,controlState,scanSaved,NatCommand.apply,NatCommand.effect,neq,Function.update_of_ne]
      using bKeep j neq
  · let z : State F := {b with pc:=e+5}
    have no : ¬ i+3 < 10 := by omega
    have test : DetPath P b z 1 := by
      apply DetPath.one (by simpa only [bPC] using gate)
      simp [FieldRAM.step,bLive,bPC,det_fetch gate,ptr,bKeep 8 (by decide),atStep.cutoff,no,z]
    exact ⟨z,3,walk.trans (calcPtr.trans test),rfl,bLive,by simpa [z,sourceWidthRegister,tiny] using ptr,
      bKeep,rfl,rfl,rfl⟩

set_option maxHeartbeats 2300000 in
private theorem scan_cycle {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X])
    (P : Program) (e w q i : ℕ) (s : State F) (loc : Placed P e (headerScanCode e))
    (atStep : HeaderScanAt g s e w q i) (iSmall : i < r) (wpos : 0 < w) :
    ∃ z ticks, DetPath P s z ticks ∧ HeaderScanAt g z e w q (i+1) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨a,n,path,whereAt,active,src,keep,field,ops,extent⟩ :=
    scan_select g P e w q i s loc atStep iSmall
  obtain ⟨_,_,_,_,record,back⟩ := header_sites loc
  let b := controlState scanRecord a
  let z : State F := {b with pc:=e}
  let dst := archivedWidthBase w r+i
  have small := source_below_archive w r i wpos iSmall
  have keepVal : a.naturals (a.naturals 5)=rowWidth g i := by
    rw [src,keep _ (by omega)]
    exact atStep.original i iSmall
  have val (j : ℕ) (neq : j ≠ 3) (neq' : j ≠ 4) (n₆ : j ≠ 6) (n₇ : j ≠ 7) (outside : j ≠ dst) :
      z.naturals j=a.naturals j := by
    have rd := (keep 2 (by decide)).trans atStep.anchor
    have ix := (keep 3 (by decide)).trans atStep.index
    simp (disch:=omega) [z,b,controlState,scanRecord,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,neq,neq',n₆,n₇,rd,ix,keepVal,dst,archivedWidthBase,headerAnchor,
      show 32+16384*(w+2*r)+i=16384*(w+2*r)+32+i by omega,outside]
  have high : 10 ≤ headerAnchor w r := by
    dsimp only [headerAnchor]
    omega
  have dstEq : 32+headerAnchor w r+i=dst := by
    simp only [dst,archivedWidthBase,headerAnchor]
    omega
  have storePath : DetPath P a b 7 := control_run P _ _ _ record whereAt active
  have atJump : b.pc=e+12 := by
    rw [(controlledState_frame scanRecord a).1,whereAt]
    rfl
  have on : b.status=.running := active
  have again : DetPath P b z 1 := by
    apply DetPath.one (by simpa only [atJump] using back)
    simp [FieldRAM.step,on,atJump,det_fetch back,z]
  have two := (keep 2 (by decide)).trans atStep.anchor
  have index := (keep 3 (by decide)).trans atStep.index
  have sum := (keep 4 (by decide)).trans atStep.accum
  have one := (keep 0 (by decide)).trans atStep.one
  have sep : 10 ≤ dst := by dsimp only [dst,archivedWidthBase,headerAnchor] at *; omega
  have put : z.naturals dst=rowWidth g i := by
    simp (disch := omega) [z,b,controlState,scanRecord,NatCommand.apply,NatCommand.effect,
      two,index,dstEq,keepVal]
  have reorder : HeaderScanAt g z e w q (i+1) := by
    refine ⟨rfl,on,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (val _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans one
    · exact (val _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans
        ((keep _ (by decide)).trans atStep.count)
    · exact (val _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans two
    · simp (disch := omega) [z,b,controlState,scanRecord,NatCommand.apply,NatCommand.effect,
        two,index,dstEq,one,sep]
    · simp (disch := omega) [z,b,controlState,scanRecord,NatCommand.apply,NatCommand.effect,
        two,index,dstEq,sum,keepVal,sep,rowOffset_succ]
    · exact (val _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans
        ((keep _ (by decide)).trans atStep.cutoff)
    · exact (val _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans
        ((keep _ (by decide)).trans atStep.shift)
    · have sepB : headerAnchor w r < dst := by
        dsimp only [headerAnchor,dst,archivedWidthBase]
        omega
      exact (val _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((keep _ (by omega)).trans atStep.card)
    · intro j hj
      have bounds := source_below_archive w r j wpos hj
      have below : archivedWidthBase w r ≤ dst := Nat.le_add_right _ _
      exact (val _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((keep _ (by omega)).trans (atStep.original j hj))
    · intro j hj
      by_cases eq : j=i
      · subst j
        exact put
      · have low : 10 ≤ archivedWidthBase w r+j := by dsimp only [archivedWidthBase]; omega
        have never : archivedWidthBase w r+j ≠ dst := by unfold dst; omega
        exact (val _ (by omega) (by omega) (by omega) (by omega) never).trans
          ((keep _ (by omega)).trans (atStep.written j (by omega)))
  exact ⟨z,n+(7+1),path.trans (storePath.trans again),reorder,field,ops,extent⟩

theorem scan_headers_run {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X])
    (P : Program) (e w q i n : ℕ) (s : State F) (loc : Placed P e (headerScanCode e))
    (atStep : HeaderScanAt g s e w q i) (wpos : 0 < w) (remaining : i+n=r) :
    ∃ z ticks, DetPath P s z ticks ∧ HeaderScanAt g z (e+13) w q r ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  induction n generalizing i s with
  | zero =>
    have same : i=r := by omega
    subst i
    let z : State F := {s with pc:=e+13}
    obtain ⟨fetch,_,_,_,_,_⟩ := header_sites loc
    have done : DetPath P s z 1 := by
      apply DetPath.one (by simpa only [atStep.pc] using fetch)
      simp [FieldRAM.step,atStep.live,atStep.pc,det_fetch fetch,atStep.index,atStep.count,z]
    exact ⟨z,1,done,⟨rfl,atStep.live,atStep.one,atStep.count,atStep.anchor,atStep.index,atStep.accum,
      atStep.cutoff,atStep.shift,atStep.card,atStep.original,atStep.written⟩,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,t,step,next,af,ac,aspace⟩ := scan_cycle g P e w q i s loc atStep (by omega) wpos
    obtain ⟨z,t',rest,done,zf,zc,zspace⟩ := ih (i+1) a next (by omega)
    exact ⟨z,t+t',step.trans rest,done,zf.trans af,zc.trans ac,zspace.trans aspace⟩

end ANTLocal.Ch20.Berlekamp.Machine
end
