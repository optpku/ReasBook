/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RowUpdate

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open scoped BigOperators

noncomputable def partialSample {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X])
    (c : Fin r → F) (i : ℕ) : F[X] :=
  ∑ j ∈ Finset.range i, if h : j < r then C (c ⟨j,h⟩)*g ⟨j,h⟩ else 0

theorem partialSample_zero {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (c : Fin r → F) :
    partialSample g c 0=0 := by simp [partialSample]

theorem partialSample_succ {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (c : Fin r → F)
    (i : ℕ) (h : i < r) :
    partialSample g c (i+1)=partialSample g c i+C (c ⟨i,h⟩)*g ⟨i,h⟩ := by
  simp [partialSample,Finset.sum_range_succ,h]

theorem partialSample_final {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (c : Fin r → F) :
    partialSample g c r=samplePolynomial g c := by
  unfold partialSample samplePolynomial
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

def rowPrelude : List NatCommand :=
  [.add widthPtr widthsBaseReg rowIndex,.load currentWidth widthPtr,
    .copy rowSource rowDataPtr,.copy rowTarget sampleBaseReg,.copy rowRemaining currentWidth]

def rowAdvance : List NatCommand :=
  [.add rowDataPtr rowDataPtr currentWidth,.add drawPtr drawPtr ctlOne,
    .add rowIndex rowIndex ctlOne]

def sumLoopCode (entry : ℕ) : Program :=
  [det (.branchNatEq rowIndex basisCountReg (entry+17) (entry+1))] ++
    (controlCode rowPrelude ++ (rowUpdateCode (entry+6) ++
      (controlCode rowAdvance ++ [det (.jump entry)])))

theorem sumLoopCode_length (entry : ℕ) : (sumLoopCode entry).length=17 := rfl

structure SumAt {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (c : Fin r → F) (s : State F) (entry i : ℕ) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  stored : BasisStored f g s
  index : s.naturals rowIndex=i
  dataPtr : s.naturals rowDataPtr=archivedFieldBase (f.natDegree+1)+rowOffset g (f.natDegree+1) i
  coefPtr : s.naturals drawPtr=drawBase (f.natDegree+1)+i
  samples : ∀ j : Fin r, s.fields (drawBase (f.natDegree+1)+j)=c j
  accum : ∀ j < f.natDegree+1, s.fields (sampleBase (f.natDegree+1)+j)=(partialSample g c i).coeff j

def sumNatFrame {F : Type*} (s z : State F) : Prop :=
  ∀ i, (i < rowIndex ∨ rowRemaining < i) → z.naturals i=s.naturals i

def sumFieldFrame {F : Type*} (w : ℕ) (s z : State F) : Prop :=
  ∀ i, (i < sampleBase w ∨ sampleBase w+w ≤ i) → i≠scalarTemp w → z.fields i=s.fields i

private theorem sum_loop_sites {P : Program} {entry : ℕ}
    (loc : Placed P entry (sumLoopCode entry)) :
    P[entry]?=some (det (.branchNatEq rowIndex basisCountReg (entry+17) (entry+1))) ∧
    Placed P (entry+1) (controlCode rowPrelude) ∧
    Placed P (entry+6) (rowUpdateCode (entry+6)) ∧
    Placed P (entry+13) (controlCode rowAdvance) ∧ P[entry+16]?=some (det (.jump entry)) := by
  have first := loc 0 (by rw [sumLoopCode_length]; decide)
  change P[entry+0]?=some (det (.branchNatEq rowIndex basisCountReg (entry+17) (entry+1))) at first
  have back := loc 16 (by rw [sumLoopCode_length]; decide)
  change P[entry+16]?=some (det (.jump entry)) at back
  unfold sumLoopCode at loc
  obtain ⟨_,tail⟩ := placed_append loc
  obtain ⟨a,tail⟩ := placed_append tail
  obtain ⟨b,tail⟩ := placed_append tail
  obtain ⟨c,_⟩ := placed_append tail
  exact ⟨by simpa only [Nat.add_zero] using first,a,b,c,back⟩

theorem bank_order (w : ℕ) (wpos : 0 < w) : 84*w ≤ archivedFieldBase w := by
  have a := Nat.mul_le_mul_left (512*w) wpos
  nlinarith only [a]

set_option maxHeartbeats 2500000 in
private theorem row_iteration {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (P : Program) (entry i : ℕ) (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (s : State F)
    (loc : Placed P entry (sumLoopCode entry)) (run : SumAt f g c s entry i) (active : i < r)
    (rle : r ≤ f.natDegree+1) (size : ∀ j < r, rowWidth g j ≤ f.natDegree+1) :
    ∃ z, DetPath P s z (11+7*rowWidth g i) ∧ SumAt f g c z entry (i+1) ∧
      sumNatFrame s z ∧ sumFieldFrame (f.natDegree+1) s z ∧
      z.fieldOps=s.fieldOps+2*rowWidth g i ∧
      z.fieldSpace ≤ max s.fieldSpace (archivedFieldBase (f.natDegree+1)+rowOffset g (f.natDegree+1) r) := by
  let w := f.natDegree+1
  change r ≤ w at rle
  have wpos : 0 < w := by unfold w; omega
  let src := archivedFieldBase w+rowOffset g w i
  let dst := sampleBase w
  let aPtr := drawBase w+i
  let temp := scalarTemp w
  let n := rowWidth g i
  obtain ⟨guard,prep,inner,advance,back⟩ := sum_loop_sites loc
  let a : State F := {s with pc:=entry+1}
  let b := controlState rowPrelude a
  have nle : n ≤ w := size i active
  have beforeBank : 84*w ≤ archivedFieldBase w := bank_order w (by unfold w; omega)
  have test : DetPath P s a 1 := by
    apply DetPath.one (by simpa only [run.pc] using guard)
    have notDone : i≠r := by omega
    simp [FieldRAM.step,run.live,run.pc,det_fetch guard,run.index,run.stored.count,notDone,a]
  have setup : DetPath P a b 5 := control_run P _ _ _ prep rfl run.live
  have bWidth : b.naturals currentWidth=n := by
    have outside : archivedWidthBase w r+i≠widthPtr := by
      dsimp only [archivedWidthBase,w,widthPtr]
      omega
    have width := run.stored.rowWidths i active
    simp [b,a,controlState,rowPrelude,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      run.stored.widthBase,run.stored.zero,run.index,Function.update_of_ne outside,width,n,w]
  have bState : RowAt b (entry+6) src dst aPtr temp n := by
    refine ⟨rfl,run.live,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [b,a,controlState,rowPrelude,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        run.stored.widthBase,run.stored.zero,run.stored.one,run.stored.sample,run.stored.temp,
        run.index,run.dataPtr,run.coefPtr,run.stored.rowWidths i active,w,src,dst,aPtr,temp,n,
        Function.update_of_ne (by dsimp only [widthPtr,archivedWidthBase]; omega :
          archivedWidthBase (f.natDegree+1) r+i≠widthPtr)]
  obtain ⟨m,row,next,kn,kc,ks,values,other⟩ :=
    row_update_run P (entry+6) src dst aPtr temp n b inner bState
      (.inr (by dsimp only [src,dst,sampleBase]; omega))
      (.inr (by dsimp only [aPtr,drawBase,dst,sampleBase]; omega))
      (.inr (by dsimp only [temp,scalarTemp,dst,sampleBase]; omega))
      (.inl (by dsimp only [temp,scalarTemp,src]; omega))
      (by dsimp only [temp,scalarTemp,aPtr,drawBase]; omega)
  let p := controlState rowAdvance m
  let z : State F := {p with pc:=entry}
  have trail : DetPath P m p 3 := control_run P _ _ _ advance next.pc next.live
  have pLive : p.status=.running := next.live
  have pPC : p.pc=entry+16 := by
    rw [(controlledState_frame rowAdvance m).1,next.pc]
    rfl
  have exit : DetPath P p z 1 := by
    apply DetPath.one (by simpa only [pPC] using back)
    simp [FieldRAM.step,pLive,pPC,det_fetch back,z]
  have keep : sumNatFrame s z := by
    intro j outside
    have br (v : ℕ) (h₁ : rowIndex≤v) (h₂ : v≤rowRemaining) : j≠v := by omega
    have hp : z.naturals j=m.naturals j := by
      simp [z,p,controlState,rowAdvance,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
        br rowIndex le_rfl (by decide),br rowDataPtr (by decide) (by decide),br drawPtr (by decide) (by decide)]
    rw [hp,kn _ (br rowSource (by decide) (by decide)) (br rowTarget (by decide) (by decide))
      (br rowRemaining (by decide) le_rfl)]
    simp [b,a,controlState,rowPrelude,NatCommand.apply,NatCommand.copy,NatCommand.effect,Function.update_of_ne,
      br widthPtr (by decide) (by decide),br currentWidth (by decide) (by decide),
      br rowSource (by decide) (by decide),br rowTarget (by decide) (by decide),
      br rowRemaining (by decide) le_rfl]
  have frame : sumFieldFrame w s z := by
    intro j out ne
    exact other j (by dsimp only [dst,n]; omega) ne
  have stored : BasisStored f g z := by
    apply run.stored.frame
    · intro j hj
      apply keep
      rcases hj with small|big
      · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
          sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at small
        left
        change j < 311
        omega
      · right
        dsimp only [archivedWidthBase,rowRemaining] at *
        omega
    · intro j hj
      change archivedFieldBase w ≤ j at hj
      apply frame
      · right
        dsimp only [sampleBase]
        omega
      · dsimp only [scalarTemp]
        omega
  have mIdx : m.naturals rowIndex=i := by
    rw [kn _ (by decide) (by decide) (by decide)]
    exact run.index
  have mWidth : m.naturals currentWidth=n := (kn _ (by decide) (by decide) (by decide)).trans bWidth
  have mData : m.naturals rowDataPtr=src := by
    rw [kn _ (by decide) (by decide) (by decide)]
    exact run.dataPtr
  refine ⟨z,?_,⟨rfl,pLive,stored,?_,?_,?_,?_,?_⟩,keep,frame,kc,?_⟩
  · have ticks : 1+(5+((7*n+1)+(3+1)))=11+7*rowWidth g i := by unfold n; omega
    exact ticks ▸ test.trans (setup.trans (row.trans (trail.trans exit)))
  · simp [z,p,controlState,rowAdvance,NatCommand.apply,NatCommand.effect,mIdx,next.one]
  · simp [z,p,controlState,rowAdvance,NatCommand.apply,NatCommand.effect,mData,mWidth,src,n,rowOffset_succ,add_assoc,w]
  · simp [z,p,controlState,rowAdvance,NatCommand.apply,NatCommand.effect,next.factor,next.one,aPtr,add_assoc,w]
  · intro j
    rw [frame _ (.inr (by dsimp only [sampleBase,drawBase]; omega))
      (by dsimp only [drawBase,scalarTemp]; have hj := j.isLt; omega)]
    exact run.samples j
  · intro j hj
    rw [partialSample_succ g c i active,coeff_add,coeff_C_mul]
    by_cases h : j < n
    · change m.fields (dst+j)=_
      rw [values j h]
      exact congrArg₂ (·+·) (run.accum j hj)
        (congrArg₂ (·*·) (run.samples ⟨i,active⟩) (run.stored.coeffs ⟨i,active⟩ j h))
    · change m.fields (dst+j)=_
      have width := rowWidth_of_lt g i active
      have vanish : (g ⟨i,active⟩).coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [vanish,mul_zero,add_zero,other _ (.inr (by omega)) (by dsimp only [dst,sampleBase,temp,scalarTemp]; omega)]
      exact run.accum j hj
  · change m.fieldSpace ≤ max b.fieldSpace (archivedFieldBase w+rowOffset g w r)
    apply ks.trans
    apply max_le (le_max_left _ _)
    apply (max_le ?_ (max_le ?_ (max_le ?_ ?_))).trans (le_max_right _ _)
    · have h := rowOffset_mono g w (show i+1 ≤ r by omega)
      rw [rowOffset_succ] at h
      dsimp only [src,n]
      omega
    · dsimp only [dst,sampleBase]
      omega
    · dsimp only [aPtr,drawBase]
      omega
    · dsimp only [temp,scalarTemp]
      omega

theorem sum_loop_run {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (P : Program) (entry i remaining : ℕ) (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F)
    (s : State F) (loc : Placed P entry (sumLoopCode entry)) (run : SumAt f g c s entry i)
    (rle : r ≤ f.natDegree+1) (size : ∀ j < r, rowWidth g j ≤ f.natDegree+1)
    (left : i+remaining=r) :
    let w := f.natDegree+1
    let span := rowOffset g w r-rowOffset g w i
    ∃ z, DetPath P s z (11*remaining+7*span+1) ∧ SumAt f g c z (entry+17) r ∧
      sumNatFrame s z ∧ sumFieldFrame w s z ∧ z.fieldOps=s.fieldOps+2*span ∧
      z.fieldSpace ≤ max s.fieldSpace (archivedFieldBase w+rowOffset g w r) := by
  let w := f.natDegree+1
  induction remaining generalizing i s with
  | zero =>
    have eq : i=r := by omega
    subst i
    obtain ⟨guard,_,_,_,_⟩ := sum_loop_sites loc
    let z : State F := {s with pc:=entry+17}
    have went : DetPath P s z 1 := by
      apply DetPath.one (by simpa only [run.pc] using guard)
      simp [FieldRAM.step,run.live,run.pc,det_fetch guard,run.index,run.stored.count,z]
    refine ⟨z,?_,⟨rfl,run.live,?_,run.index,run.dataPtr,run.coefPtr,run.samples,run.accum⟩,
      fun _ _ => rfl,fun _ _ _ => rfl,?_,le_max_left _ _⟩
    · simpa using went
    · exact run.stored.frame (fun _ _ => rfl) (fun _ _ => rfl)
    · simp [z]
  | succ n ih =>
    have small : i < r := by omega
    obtain ⟨m,one,next,keep,frame,cost,space⟩ := row_iteration P entry i f g c s loc run small rle size
    obtain ⟨z,tail,ended,keepz,framez,costz,spacez⟩ := ih (i+1) m next (by omega)
    have mono := rowOffset_mono g w (show i+1 ≤ r by omega)
    have span : (rowOffset g w r-rowOffset g w (i+1))+rowWidth g i =
        rowOffset g w r-rowOffset g w i := by
      rw [rowOffset_succ] at mono ⊢
      omega
    have stepCount : 11+7*rowWidth g i+(11*n+7*(rowOffset g w r-rowOffset g w (i+1))+1) =
        11*(n+1)+7*(rowOffset g w r-rowOffset g w i)+1 := by omega
    refine ⟨z,stepCount ▸ one.trans tail,ended,fun j out => (keepz j out).trans (keep j out),
      fun j out ne => (framez j out ne).trans (frame j out ne),?_,?_⟩
    · change z.fieldOps=s.fieldOps+2*(rowOffset g w r-rowOffset g w i)
      change z.fieldOps=m.fieldOps+2*(rowOffset g w r-rowOffset g w (i+1)) at costz
      rw [costz,cost]
      omega
    · exact spacez.trans (max_le space (le_max_right _ _))

end ANTLocal.Ch20.Berlekamp.Machine
end
