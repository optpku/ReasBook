/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundExec
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisInput
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

abbrev loadPoolAt := 512
abbrev loadGate := loadPoolAt+8
def poolLoadInit : List NatCommand :=
  [.constant 400 0,.constant 401 4,.add 401 401 390,.add 401 401 392,
   .constant 402 10000,.constant 403 128,.mul 403 403 391,.add moveSrc 304 305]
def poolLoadPorts : List NatCommand := [.load moveCount 401,.store 402 moveCount,.copy moveDst 403]
def poolLoadNext : List NatCommand :=
  [.add 400 400 ctlOne,.add 401 401 ctlOne,.add 402 402 ctlOne,.add 403 403 391]
def poolLoadLoop : Program :=
  [det (.branchNatEq 400 393 dispatchAt (loadGate+1))] ++ (controlCode poolLoadPorts ++
    (deterministic (moveCode (loadGate+4)) ++
      (controlCode poolLoadNext ++ [det (.jump loadGate)])))
def poolLoadCode : Program := controlCode poolLoadInit ++ poolLoadLoop

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

structure PoolSource (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (ps : List F[X]) (s : State F) : Prop where
  basis : BasisStored f g s
  draws : ∀ i : Fin r, s.fields (drawBase (f.natDegree+1)+i)=c i
  vault : s.naturals 390=65536*(f.natDegree+1)
  width : s.naturals 391=f.natDegree+1
  rank : s.naturals 392=r
  count : s.naturals 393=ps.length
  widths : ∀ i (hi : i<ps.length), s.naturals (65536*(f.natDegree+1)+4+r+i)=ps[i].natDegree+1
  cells : ∀ i (hi : i<ps.length) j (_ : j<ps[i].natDegree+1),
    s.fields (archivedFieldBase (f.natDegree+1)+rowOffset g (f.natDegree+1) r+(fieldPrefix ps i).length+j)=ps[i].coeff j
  space : s.fieldSpace ≤ maxSpace f.natDegree

private def kept (n j : ℕ) : Prop :=
  (j < 240 ∨ 242 < j) ∧ (j < 400 ∨ 403 < j) ∧ (j < 10000 ∨ 10000+n ≤ j)

private structure PoolCursor (f : F[X]) (g : Fin r → F[X]) (ps : List F[X]) (orig s : State F) (i : ℕ) : Prop where
  pc : s.pc=loadGate
  live : s.status=.running
  index : s.naturals 400=i
  widthsAt : s.naturals 401=65536*(f.natDegree+1)+4+r+i
  destAt : s.naturals 402=widthAddress i
  fieldsAt : s.naturals 403=poolAddress (f.natDegree+1) i
  sourceAt : s.naturals moveSrc=archivedFieldBase (f.natDegree+1)+rowOffset g (f.natDegree+1) r+(fieldPrefix ps i).length
  nats : ∀ j, kept ps.length j → s.naturals j=orig.naturals j
  fields : ∀ j, j < 128*(f.natDegree+1) ∨ archivedFieldBase (f.natDegree+1) ≤ j → s.fields j=orig.fields j
  copied : ∀ k (_ : k < i) (hk : k<ps.length), FactorSlot s (f.natDegree+1) k ps[k]
  space : s.fieldSpace ≤ maxSpace f.natDegree
  cost : s.fieldOps=orig.fieldOps

private theorem poolInit_run (P : Program) (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F)
    (ps : List F[X]) (s : State F) (loc : Placed P loadPoolAt (controlCode poolLoadInit))
    (pc : s.pc=loadPoolAt) (live : s.status=.running) (raw : PoolSource f g c ps s) :
    let z := controlState poolLoadInit s
    DetPath P s z 8 ∧ PoolCursor f g ps s z 0 := by
  refine ⟨control_run P _ _ _ loc pc live,?_⟩
  refine ⟨?_,live,?_,?_,?_,?_,?_,?_,fun _ _ => rfl,by omega,raw.space,rfl⟩
  · rw [(controlledState_frame poolLoadInit s).1,pc]; rfl
  · rfl
  · simp [controlState,poolLoadInit,NatCommand.apply,NatCommand.effect,raw.vault,raw.rank,Nat.add_comm 4]
  · rfl
  · simp [controlState,poolLoadInit,NatCommand.apply,NatCommand.effect,raw.width,poolAddress]
  · simp [controlState,poolLoadInit,NatCommand.apply,NatCommand.effect,raw.basis.fieldBase,raw.basis.span,fieldPrefix]
  · intro j hj
    simp only [kept] at hj
    simp (disch:=omega) [controlState,poolLoadInit,NatCommand.apply,NatCommand.effect,moveSrc]

private theorem loadRound (P : Program) (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F)
    (ps : List F[X]) (original s : State F) (i : ℕ)
    (loc : Placed P loadGate poolLoadLoop) (raw : PoolSource f g c ps original)
    (agenda : BlockAgenda f ps) (rle : r≤f.natDegree)
    (widths : ∀ j<r, rowWidth g j ≤ f.natDegree+1)
    (atGate : PoolCursor f g ps original s i) (inRange : i<ps.length) :
    ∃ t z, DetPath P s z t ∧ PoolCursor f g ps original z (i+1) := by
  let W := f.natDegree+1
  let n := ps[i].natDegree+1
  let dst := poolAddress W i
  let src := archivedFieldBase W+rowOffset g W r+(fieldPrefix ps i).length
  have stride : n ≤ W := agenda.width (List.getElem_mem ..)
  have poolBelow : dst+n ≤ archivedFieldBase W :=
    (poolAddress_space inRange stride).trans ((Nat.mul_le_mul_right W (Nat.le_succ _)).trans
      (archive_after_pool f.natDegree ps.length agenda.slotCount))
  have destLow : 128*W ≤ dst := by dsimp [dst,poolAddress];omega
  have r0 : r≤W := by unfold W;omega
  have span := span_in_work_bound (f:=f) rle widths
  have packed := packed_length ps
  rw [agenda.totalDegree] at packed
  have pref := fieldPrefix_length ps (i+1)
  have previous : (fieldPrefix ps (i+1)).length=(fieldPrefix ps i).length+n := by
    rw [fieldPrefix_succ ps inRange,List.length_append];simp [polynomialCoefficients,n]
  rw [previous] at pref
  have srcBound : src+n≤maxSpace f.natDegree := by
    have slots := agenda.slotCount
    have room : f.natDegree+ps.length ≤ 2*W^2 := by
      have h : W ≤ W*W := by apply (Nat.mul_one W).symm.trans_le;exact Nat.mul_le_mul_left W (by dsimp [W];omega)
      rw [pow_two];dsimp [W] at *;omega
    have room' : archivedFieldBase W=512*W^2 := by dsimp only [archivedFieldBase];ring
    change rowOffset g W r ≤ W^2 at span
    change _ ≤ 520*W^2
    dsimp only [src]
    rw [room']
    omega
  obtain ⟨gate,tail⟩ := placed_append loc
  obtain ⟨pre,tail⟩ := placed_append tail
  obtain ⟨loop,tail⟩ := placed_append tail
  obtain ⟨post,back⟩ := placed_append tail
  have fetch : P[loadGate]?=some (det (.branchNatEq 400 393 dispatchAt (loadGate+1))) := by simpa using gate 0 (by decide)
  have total : s.naturals 393=ps.length := (atGate.nats 393 (by simp [kept])).trans raw.count
  let a : State F := {s with pc:=loadGate+1}
  have test : DetPath P s a 1 := by
    simpa only [atGate.index,total,if_neg (Nat.ne_of_lt inRange)] using eq_branch_run P s fetch atGate.pc atGate.live
  let b := controlState poolLoadPorts a
  have ports : DetPath P a b 3 := control_run P _ _ _ pre rfl atGate.live
  have wid : s.naturals (s.naturals 401)=n := by
    rw [atGate.widthsAt,atGate.nats,raw.widths i inRange]
    unfold kept
    have h := agenda.slotCount
    omega
  have one := (atGate.nats ctlOne (by simp [kept,ctlOne])).trans raw.basis.one
  have zero := (atGate.nats ctlZero (by simp [kept,ctlZero])).trans raw.basis.zero
  have target : s.naturals 402=10000+i := atGate.destAt
  have natsB : b.naturals=Function.update
      (Function.update (Function.update s.naturals moveCount n) (widthAddress i) n) moveDst dst := by
    simp (disch:=omega) [b,a,controlState,poolLoadPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      wid,target,widthAddress,zero,moveCount,moveDst,ctlZero,atGate.fieldsAt,dst,W]
  have m0 : MoveAt b (loadGate+4) src dst n := by
    refine ⟨rfl,atGate.live,?_,?_,?_,?_,?_⟩ <;>
      simp (disch:=omega) [natsB,widthAddress,moveCount,moveDst,moveSrc,ctlZero,ctlOne,
        zero,one,atGate.sourceAt,src,W]
  obtain ⟨m,ran,finished,keepM,ops,space,copied,frame⟩ := move_run P (loadGate+4) src dst n b loop m0
    (.inr (poolBelow.trans (by dsimp [src];omega)))
  let y := controlState poolLoadNext m
  have after : DetPath P m y 4 := control_run P _ _ _ post finished.pc finished.running
  have here : y.pc=loadGate+14 := by rw [(controlledState_frame poolLoadNext m).1,finished.pc];rfl
  have jmp : P[loadGate+14]?=some (det (.jump loadGate)) := by
    have : Placed P (loadGate+14) [det (.jump loadGate)] := back
    simpa using this 0 (by decide)
  let z : State F := {y with pc:=loadGate}
  have reset : DetPath P y z 1 := jump_run P y jmp here finished.running
  have kn (j : ℕ) (h₁ : j<240 ∨ 242<j) (h₂ : j≠widthAddress i) : m.naturals j=s.naturals j := by
    rw [keepM,natsB]
    all_goals simp (disch:=omega) [h₂,moveSrc,moveDst,moveCount] <;> omega
  have widthM : m.naturals (widthAddress i)=n := by
    rw [keepM,natsB]
    all_goals simp (disch:=omega) [widthAddress,moveSrc,moveDst,moveCount] <;> omega
  have oneM : m.naturals ctlOne=1 := (kn _ (by decide) (by dsimp [ctlOne,widthAddress];omega)).trans one
  have widthReg : m.naturals 391=W :=
    (kn _ (by decide) (by dsimp [widthAddress];omega)).trans ((atGate.nats _ (by simp [kept])).trans raw.width)
  have mindex := (kn 400 (by decide) (by dsimp [widthAddress];omega)).trans atGate.index
  have mnw := (kn 401 (by decide) (by dsimp [widthAddress];omega)).trans atGate.widthsAt
  have mnd := (kn 402 (by decide) (by dsimp [widthAddress];omega)).trans atGate.destAt
  have mnf := (kn 403 (by decide) (by dsimp [widthAddress];omega)).trans atGate.fieldsAt
  have nextKeep (j : ℕ) (apart : j<400 ∨ 403<j) : z.naturals j=m.naturals j := by
    simp (disch:=omega) [z,y,controlState,poolLoadNext,NatCommand.apply,NatCommand.effect]
  have range : dst+n ≤ src := poolBelow.trans (by dsimp [src];omega)
  refine ⟨_,z,test.trans (ports.trans (ran.trans (after.trans reset))),rfl,finished.running,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [z,y,controlState,poolLoadNext,NatCommand.apply,NatCommand.effect,mindex,oneM]
  · simp [z,y,controlState,poolLoadNext,NatCommand.apply,NatCommand.effect,mnw,oneM,Nat.add_assoc]
  · simp [z,y,controlState,poolLoadNext,NatCommand.apply,NatCommand.effect,mnd,oneM,widthAddress,Nat.add_assoc]
  · simp [z,y,controlState,poolLoadNext,NatCommand.apply,NatCommand.effect,mnf,widthReg,poolAddress,W,Nat.add_mul,Nat.add_assoc]
  · rw [nextKeep moveSrc (by decide),finished.src,previous]
    dsimp only [src,W]
    omega
  · intro j hj
    obtain ⟨h₁,h₂,h₃⟩ := hj
    rw [nextKeep j h₂,kn j h₁ (by dsimp [widthAddress];omega)]
    exact atGate.nats _ ⟨h₁,h₂,h₃⟩
  · intro j hj
    change j < 128*W ∨ archivedFieldBase W ≤ j at hj
    have apart : j<dst ∨ dst+n≤j :=
      hj.elim (fun low => .inl (low.trans_le destLow)) (fun high => .inr (poolBelow.trans high))
    exact (frame _ apart).trans (atGate.fields _ hj)
  · intro k hk hk'
    by_cases eq : k=i
    · subst k
      refine ⟨(nextKeep _ (by dsimp [widthAddress];omega)).trans widthM,stride,?_⟩
      intro j hj
      have fixed := atGate.fields (src+j) (.inr (by
        change archivedFieldBase W ≤ archivedFieldBase W+_+_+j
        exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
      exact (copied j hj).trans (fixed.trans (raw.cells i inRange j hj))
    · have lt : k < i := by omega
      apply (atGate.copied k lt hk').frame
      · rw [nextKeep _ (by dsimp [widthAddress];omega)]
        exact kn _ (.inr (by dsimp [widthAddress];omega)) (by dsimp [widthAddress];omega)
      · intro j hj
        have apart := poolAddress_apart (stride:=W) lt
        have fit := (atGate.copied k lt hk').span
        change ps[k].natDegree+1 ≤ W at fit
        exact frame _ (.inl ((Nat.add_lt_add_left (hj.trans_le fit) (poolAddress W k)).trans_le apart))
  · exact space.trans (max_le atGate.space (max_le srcBound (poolBelow.trans (archive_fits _))))
  · exact ops.trans atGate.cost

private theorem poolRest (P : Program) (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F)
    (ps : List F[X]) (original : State F) (loc : Placed P loadGate poolLoadLoop)
    (raw : PoolSource f g c ps original) (agenda : BlockAgenda f ps)
    (rle : r≤f.natDegree) (widths : ∀ j<r, rowWidth g j ≤ f.natDegree+1)
    (todo i : ℕ) (s : State F) (h : i+todo=ps.length) (cur : PoolCursor f g ps original s i) :
    ∃ t m, DetPath P s m t ∧ PoolCursor f g ps original m ps.length := by
  induction todo generalizing i s with
  | zero =>
    have he : i=ps.length := by omega
    exact ⟨0,s,.nil _,he ▸ cur⟩
  | succ n ih =>
    obtain ⟨a,mid,one,next⟩ := loadRound P f g c ps original s i loc raw agenda rle widths cur (by omega)
    obtain ⟨b,z,more,doneAt⟩ := ih (i+1) mid (by omega) next
    exact ⟨a+b,z,one.trans more,doneAt⟩

theorem poolLoad_run (P : Program) (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F)
    (ps : List F[X]) (s : State F) (loc : Placed P loadPoolAt poolLoadCode)
    (pc : s.pc=loadPoolAt) (live : s.status=.running) (raw : PoolSource f g c ps s)
    (agenda : BlockAgenda f ps) (rle : r≤f.natDegree) (widths : ∀ j<r, rowWidth g j ≤ f.natDegree+1) :
    ∃ t z, DetPath P s z t ∧ ReadyForSum f g c ps z ∧ z.fieldOps=s.fieldOps := by
  obtain ⟨pre,loop⟩ := placed_append loc
  obtain ⟨init,cur⟩ := poolInit_run P f g c ps s pre pc live raw
  obtain ⟨k,m,ran,last⟩ := poolRest P f g c ps s loop raw agenda rle widths ps.length 0 _ (by simp) cur
  obtain ⟨gate,_⟩ := placed_append (show Placed P loadGate poolLoadLoop from loop)
  have fetch : P[loadGate]?=some (det (.branchNatEq 400 393 dispatchAt (loadGate+1))) := by simpa using gate 0 (by decide)
  have cnt := (last.nats 393 (by simp [kept])).trans raw.count
  let z : State F := {m with pc:=dispatchAt}
  have exit : DetPath P m z 1 := by
    simpa only [last.index,cnt,if_true] using eq_branch_run P m fetch last.pc last.live
  refine ⟨_,z,init.trans (ran.trans exit),⟨rfl,last.live,?_,fun i hi => ?_,?_,cnt,last.space⟩,last.cost⟩
  · apply raw.basis.frame
    · intro j h
      apply last.nats
      rcases h with low|hi
      · rcases (by simpa [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
            sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne] using low :
            j=300 ∨ j=301 ∨ j=302 ∨ j=303 ∨ j=304 ∨ j=305 ∨ j=306 ∨ j=307 ∨ j=308 ∨ j=245 ∨ j=246) with
            h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> simp [kept]
      · have slots := agenda.slotCount
        dsimp only [archivedWidthBase] at hi
        dsimp only [kept]; omega
    · exact fun j hj => last.fields j (.inr hj)
  · exact (last.copied i hi hi).frame rfl (fun _ _ => rfl)
  · intro j
    have h : (j:ℕ)<r := j.isLt
    exact (last.fields _ (.inl (by dsimp only [drawBase];omega))).trans (raw.draws j)

end ANTLocal.Ch20.Berlekamp.B2Machine
end
