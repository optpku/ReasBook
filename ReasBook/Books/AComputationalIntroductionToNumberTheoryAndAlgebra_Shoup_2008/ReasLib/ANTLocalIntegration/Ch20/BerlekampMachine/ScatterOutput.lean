/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.OutputCode

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation EDFMachine

def firstWidthValue {F : Type*} [Field F] (ps : List F[X]) : ℕ :=
  (ps[0]?.map (fun p => p.natDegree+1)).getD 0

structure WidthArchive {F : Type*} [Field F] (s : State F) (ps : List F[X]) (span : ℕ) : Prop where
  widths : ∀ j (hj : j < ps.length), s.naturals (archiveBase ps.length+j)=ps[j].natDegree+1
  sentinel : s.naturals (archiveBase ps.length+ps.length)=0
  first : s.naturals (archiveBase ps.length+ps.length+1)=firstWidthValue ps
  area : s.naturals (archiveBase ps.length+ps.length+2)=span

structure ScatterOutputAt {F : Type*} [Field F] (s : State F) (pc i span : ℕ)
    (ps : List F[X]) : Prop where
  pcEq : s.pc=pc
  live : s.status=.running
  dest : s.naturals 0=2*i+2
  source : s.naturals 1=archiveBase ps.length+i
  one : s.naturals 2=1
  archive : WidthArchive s ps span
  written : ∀ j (_ : 1 ≤ j) (_ : j < i) (hj : j < ps.length),
    s.naturals (2*j+2)=ps[j].natDegree+1 ∧ s.naturals (2*j+3)=1

private theorem scattered_keep_archive {F : Type*} [Field F] {s z : State F} {ps : List F[X]} {span : ℕ}
    (a : WidthArchive s ps span)
    (keep : ∀ j, archiveBase ps.length ≤ j → z.naturals j=s.naturals j) :
    WidthArchive z ps span := by
  exact ⟨fun _ hj => (keep _ (by omega)).trans (a.widths _ hj),
    (keep _ (by omega)).trans a.sentinel,(keep _ (by omega)).trans a.first,(keep _ (by omega)).trans a.area⟩

private theorem scatter_sites {P : Program} {entry : ℕ}
    (loc : Placed P entry (scatterLoop entry)) :
    Placed P entry (controlCode archiveRead) ∧
    P[entry+1]?=some (det (.branchNatLt 3 2 (entry+8) (entry+2))) ∧
    Placed P (entry+2) (controlCode scatterWrites) ∧
    P[entry+7]?=some (det (.jump entry)) := by
  have h1 := loc 1 (by change 1 < 8;decide)
  have h7 := loc 7 (by change 7 < 8;decide)
  simp only [scatterLoop,List.append_assoc] at loc
  obtain ⟨read,rest⟩ := placed_append loc
  obtain ⟨_,rest⟩ := placed_append rest
  obtain ⟨body,_⟩ := placed_append rest
  exact ⟨read,h1,body,h7⟩

private theorem read_archive_run {F : Type*} [Field F] (P : Program) (entry i span : ℕ)
    (ps : List F[X]) (s : State F) (h : ScatterOutputAt s entry i span ps)
    (atRead : Placed P entry (controlCode archiveRead))
    (atBranch : P[entry+1]?=some (det (.branchNatLt 3 2 (entry+8) (entry+2))))
    (v : ℕ) (value : s.naturals (archiveBase ps.length+i)=v) :
    let z := {controlState archiveRead s with pc:=if v < 1 then entry+8 else entry+2}
    DetPath P s z 2 ∧ z.status=.running ∧ z.naturals 3=v ∧
      (∀ p, p ≠ 3 → z.naturals p=s.naturals p) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  let read := controlState archiveRead s
  let z := {read with pc:=if v < 1 then entry+8 else entry+2}
  have once : DetPath P s read 1 := control_run P _ _ _ atRead h.pcEq h.live
  have pos : read.pc=entry+1 := by
    rw [(controlledState_frame archiveRead s).1,h.pcEq]
    rfl
  have found : P[read.pc]?=some (det (.branchNatLt 3 2 (entry+8) (entry+2))) := pos.symm ▸ atBranch
  have reg : read.naturals 3=v := by simp [read,controlState,archiveRead,NatCommand.apply,NatCommand.effect,h.source,value]
  have nats (p : ℕ) (ne : p ≠ 3) : read.naturals p=s.naturals p := by
    simp [read,controlState,archiveRead,NatCommand.apply,NatCommand.effect,Function.update_of_ne ne]
  have live : read.status=.running := h.live
  have next : DetPath P read z 1 := DetPath.one found
    (by simp [FieldRAM.step,live,det_fetch found,reg,nats 2 (by decide),h.one,z])
  exact ⟨once.trans next,live,reg,nats,rfl,rfl,rfl⟩

set_option maxHeartbeats 1500000 in
private theorem scatter_item {F : Type*} [Field F] (P : Program) (entry i span : ℕ)
    (ps : List F[X]) (s : State F) (start : ScatterOutputAt s entry i span ps)
    (loc : Placed P entry (scatterLoop entry)) (lo : 1 ≤ i) (hi : i < ps.length) :
    ∃ z, DetPath P s z 8 ∧ ScatterOutputAt z entry (i+1) span ps ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  let width := ps[i].natDegree+1
  obtain ⟨read,branch,body,back⟩ := scatter_sites loc
  let a := {controlState archiveRead s with pc:=entry+2}
  have nz : ¬width < 1 := by dsimp [width];omega
  have qr := read_archive_run P entry i span ps s start read branch width (start.archive.widths i hi)
  simp only [if_neg nz] at qr
  obtain ⟨entered,active,widthVal,frame,allFields,allOps,allSpace⟩ := qr
  have entered : DetPath P s a 2 := entered
  have active : a.status=.running := active
  have frame (j : ℕ) (hj : j ≠ 3) : a.naturals j=s.naturals j := frame j hj
  have dest := (frame 0 (by decide)).trans start.dest
  have src := (frame 1 (by decide)).trans start.source
  have one := (frame 2 (by decide)).trans start.one
  let mid := controlState scatterWrites a
  let z := {mid with pc:=entry}
  have copied : DetPath P a mid 5 := control_run P _ _ _ body rfl active
  have pos : mid.pc=entry+7 := by
    rw [(controlledState_frame scatterWrites a).1]
    rfl
  have found : P[mid.pc]?=some (det (.jump entry)) := pos.symm ▸ back
  have activeMid : mid.status=.running := active
  have jumped : DetPath P mid z 1 := DetPath.one found
    (by simp [FieldRAM.step,activeMid,det_fetch found,z])
  have arranged : z.naturals =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update a.naturals (2*i+2) width) 0 (2*i+3))
            (2*i+3) 1) 0 (2*i+4)) 1 (archiveBase ps.length+i+1) := by
    have wv : a.naturals 3=width := widthVal
    simp (disch:=omega) [z,mid,controlState,scatterWrites,NatCommand.apply,NatCommand.effect,
      dest,src,one,wv,Nat.add_assoc]
  refine ⟨z,entered.trans (copied.trans jumped),⟨rfl,activeMid,?_,?_,?_,?_,?_⟩,
    allFields,allOps,allSpace⟩
  · rw [arranged]
    simp (disch:=omega)
    omega
  · simp [arranged,Nat.add_assoc]
  · simp (disch:=omega) [arranged,one]
  · apply scattered_keep_archive start.archive
    intro j hj
    have xx : 2*ps.length+3 < archiveBase ps.length := by dsimp [archiveBase];omega
    rw [arranged]
    simp (disch:=omega) [frame j (by omega)]
  · intro j loJ hiJ valid
    by_cases eq : j=i
    · subst j
      simp (disch:=omega) [arranged,width]
    · obtain ⟨w,m⟩ := start.written j loJ (by omega) valid
      simp (disch:=omega) [arranged,frame (2*j+2) (by omega),frame (2*j+3) (by omega),w,m]

theorem scatter_continue {F : Type*} [Field F] (P : Program) (entry i span n : ℕ)
    (ps : List F[X]) (s : State F) (start : ScatterOutputAt s entry i span ps)
    (loc : Placed P entry (scatterLoop entry)) (lo : 1 ≤ i) (remaining : i+n=ps.length) :
    ∃ t z, DetPath P s z t ∧ ScatterOutputAt z (entry+8) ps.length span ps ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  induction n generalizing i s with
  | zero =>
    have same : i=ps.length := by omega
    subst i
    obtain ⟨read,branch,_,_⟩ := scatter_sites loc
    let z := {controlState archiveRead s with pc:=entry+8}
    obtain ⟨ran,alive,_,keep,fields,ops,space⟩ :=
      read_archive_run P entry ps.length span ps s start read branch 0 start.archive.sentinel
    have out : ScatterOutputAt z (entry+8) ps.length span ps := by
      refine ⟨rfl,alive,(keep 0 (by decide)).trans start.dest,(keep 1 (by decide)).trans start.source,
        (keep 2 (by decide)).trans start.one,?_,?_⟩
      · apply scattered_keep_archive start.archive
        intro j hj
        apply keep
        unfold archiveBase at hj
        omega
      · intro j hj lo les
        obtain ⟨h₁,h₂⟩ := start.written j hj lo les
        exact ⟨(keep _ (by omega)).trans h₁,(keep _ (by omega)).trans h₂⟩
    exact ⟨2,z,ran,out,fields,ops,space⟩
  | succ n ih =>
    obtain ⟨m,ran,ready,fields,ops,space⟩ := scatter_item P entry i span ps s start loc lo (by omega)
    obtain ⟨t,z,rest,done,fieldEnd,opEnd,spaceEnd⟩ := ih (i+1) m ready (by omega) (by omega)
    exact ⟨8+t,z,ran.trans rest,done,fieldEnd.trans fields,opEnd.trans ops,spaceEnd.trans space⟩

end ANTLocal.Ch20.Berlekamp.B2Machine
end
