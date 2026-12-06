/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2LocalGenerateLayout

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.LocalGenerate
open Polynomial ANTLocal.Computation EDFMachine Machine

/-- The input width is read from the backup for the first 320 rows and directly from
the original header thereafter. Each row is accumulated using its actual dense width. -/
def pointerPorts : List NatCommand :=
  [.div widthPtr rowIndex cutoff, .sub widthPtr ctlOne widthPtr, .mul widthPtr widthPtr vault,
   .add widthPtr widthPtr rowIndex,.add widthPtr widthPtr ctlOne,.add widthPtr widthPtr ctlOne]
def dataPorts : List NatCommand :=
  [.load currentWidth widthPtr,.copy rowSource rowDataPtr,.copy rowTarget bankReg,.copy rowRemaining currentWidth]

def rowSetup := pointerPorts ++ dataPorts

def loopTape (entry : ℕ) : Program :=
  [det (.branchNatEq rowIndex rankReg (entry+22) (entry+1))] ++
    (controlCode rowSetup ++ (rowUpdateCode (entry+11) ++ (controlCode rowAdvance ++ [det (.jump entry)])))

theorem width_address (a i : ℕ) : (1-i/320)*a+i+1+1=widthAddr a i := by
  unfold widthAddr
  split
  · rename_i h
    simp [Nat.div_eq_of_lt h]
    omega
  · rename_i h
    have ge : 1 ≤ i/320 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    simp [Nat.sub_eq_zero_of_le ge, Nat.add_assoc]

structure LoopAt {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F)
    (s : State F) (entry i : ℕ) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  layout : Layout ell g s
  index : s.naturals rowIndex=i
  source : s.naturals rowDataPtr=r+rowOffset g 0 i
  scalar : s.naturals drawPtr=i
  samples : ∀ k : Fin r, s.fields k.val=c k
  coeffs : ∀ (k : Fin r) j, j<rowWidth g k → s.fields (r+rowOffset g 0 k+j)=(g k).coeff j
  sum : ∀ j<ell, s.fields (bank r ell+j)=(partialSample g c i).coeff j

private theorem loop_sites {P : Program} {e : ℕ} (h : Placed P e (loopTape e)) :
    P[e]?=some (det (.branchNatEq rowIndex rankReg (e+22) (e+1))) ∧
    Placed P (e+1) (controlCode rowSetup) ∧ Placed P (e+11) (rowUpdateCode (e+11)) ∧
    Placed P (e+18) (controlCode rowAdvance) ∧ P[e+21]?=some (det (.jump e)) := by
  have h0 := h 0 (by change 0<22; decide)
  have h21 := h 21 (by change 21<22; decide)
  unfold loopTape at h
  obtain ⟨_,tail⟩ := placed_append h
  obtain ⟨a,tail⟩ := placed_append tail
  obtain ⟨b,tail⟩ := placed_append tail
  obtain ⟨c,_⟩ := placed_append tail
  exact ⟨h0,a,b,c,h21⟩

theorem source_end_bound {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X])
    (widths : ∀ i : Fin r, (g i).natDegree+1≤ell) :
    rowOffset g 0 r≤r*ell := by
  unfold rowOffset
  simp only [Nat.zero_add]
  calc
    _ ≤ ∑ i ∈ Finset.range r, ell := Finset.sum_le_sum (fun i hi => by
      have h := Finset.mem_range.mp hi
      rw [rowWidth_of_lt g i h]
      exact widths ⟨i,h⟩)
    _ = _ := by simp

theorem Layout.frame {F : Type*} [Field F] {r : ℕ} {ell : ℕ} {g : Fin r → F[X]} {s z : State F}
    (h : Layout ell g s) (pos : 0<ell)
    (keep : ∀ j, (j<311 ∨ 318<j) → z.naturals j=s.naturals j) : Layout ell g z := by
  refine ⟨(keep _ (.inl (by decide))).trans h.zero,(keep _ (.inl (by decide))).trans h.one,
    (keep _ (.inl (by decide))).trans h.width,(keep _ (.inl (by decide))).trans h.rank,
    (keep _ (.inl (by decide))).trans h.base,(keep _ (.inl (by decide))).trans h.temp,
    (keep _ (.inl (by decide))).trans h.anchorAt,(keep _ (.inl (by decide))).trans h.cutoffAt,?_⟩
  intro i hi
  apply Eq.trans (keep _ (.inr ?_)) (h.widths i hi)
  unfold widthAddr anchor
  split <;> omega

set_option maxHeartbeats 1500000 in
private theorem row_step {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F)
    (P : Program) (e i : ℕ) (s : State F) (place : Placed P e (loopTape e))
    (atRow : LoopAt ell g c s e i) (hi : i<r) (pos : 0<ell) (widths : ∀ k : Fin r, (g k).natDegree+1≤ell) :
    ∃ z ticks, DetPath P s z ticks ∧ LoopAt ell g c z e (i+1) ∧ z.fieldOps=s.fieldOps+2*rowWidth g i := by
  let src := r+rowOffset g 0 i
  let n := rowWidth g i
  let dst := bank r ell
  have span := source_end_bound ell g widths
  have sepAll (k : Fin r) : r+rowOffset g 0 k+rowWidth g k ≤dst := by
    have m := rowOffset_mono g 0 (show k.val+1≤r by omega)
    rw [rowOffset_succ] at m
    dsimp [dst,bank];omega
  have sep := sepAll ⟨i,hi⟩
  change src+n≤dst at sep
  have nle : n≤ell := by change rowWidth g i≤ell;rw [rowWidth_of_lt g i hi];exact widths ⟨i,hi⟩
  have factor : r≤dst := by dsimp [dst,bank];omega
  obtain ⟨guard,prep,body,advance,back⟩ := loop_sites place
  let a : State F := {s with pc:=e+1}
  let b := controlState rowSetup a
  have test : DetPath P s a 1 := by
    apply DetPath.one (by simpa [atRow.pc] using guard)
    simp [FieldRAM.step,atRow.live,atRow.pc,det_fetch guard,atRow.index,atRow.layout.rank,
      show i≠r by omega,a]
  have setup : DetPath P a b 10 := control_run P _ _ _ prep rfl atRow.live
  let addr := widthAddr (anchor r ell) i
  have large : 318<addr := by dsimp only [addr,widthAddr,anchor];split <;> omega
  let pointer := controlState pointerPorts a
  have pm : pointer.naturals=Function.update s.naturals widthPtr addr := by
    have ix : s.naturals 311=i := atRow.index
    have ct : s.naturals 212=320 := atRow.layout.cutoffAt
    have one : s.naturals 246=1 := atRow.layout.one
    have anc : s.naturals 213=anchor r ell := atRow.layout.anchorAt
    simp [pointer,a,pointerPorts,controlState,NatCommand.apply,NatCommand.effect,widthPtr,rowIndex,cutoff,ctlOne,
      vault,ix,ct,one,anc,width_address,addr]
  have finishPorts : b=controlState dataPorts pointer := by
    simp only [b,rowSetup,pointer,controlState,List.foldl_append]
  have registers : b.naturals=Function.update (Function.update (Function.update
      (Function.update (Function.update s.naturals widthPtr addr) currentWidth n)
        rowSource src) rowTarget dst) rowRemaining n := by
    have read : s.naturals addr=n := atRow.layout.widths i hi
    have different : addr≠314 := by omega
    rw [finishPorts]
    have dz : s.naturals 245=0 := atRow.layout.zero
    have bankR : s.naturals 216=dst := atRow.layout.base
    have srcR : s.naturals 312=src := atRow.source
    simp [dataPorts,controlState,NatCommand.apply,NatCommand.copy,NatCommand.effect,pm,
      widthPtr,currentWidth,rowSource,rowTarget,rowRemaining,bankReg,ctlZero,rowDataPtr,
      different,read,srcR,bankR,dz]
  have width : b.naturals currentWidth=n := by rw [registers];rfl
  have start : RowAt b (e+11) src dst i (dst+ell) n := by
    refine ⟨rfl,atRow.live,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [registers]
    all_goals first | rfl | exact atRow.scalar | exact atRow.layout.temp | exact atRow.layout.zero | exact atRow.layout.one
  obtain ⟨m,row,endRow,kn,ops,_,vals,frame⟩ := row_update_run P _ src dst i (dst+ell) n b body start
    (.inl sep) (.inl (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega)
  let u := controlState rowAdvance m
  let z : State F := {u with pc:=e}
  have inc : DetPath P m u 3 := control_run P _ _ _ advance endRow.pc endRow.live
  have uPC : u.pc=e+21 := by rw [(controlledState_frame rowAdvance m).1,endRow.pc]; rfl
  have backAt : DetPath P u z 1 := by
    apply DetPath.one (by simpa only [uPC] using back)
    have live : u.status=.running := endRow.live
    simp [FieldRAM.step,live,uPC,det_fetch back,z]
  have preserved (j : ℕ) (away : j<311 ∨ 318<j) : z.naturals j=s.naturals j := by
    have hz : z.naturals j=m.naturals j := by
      simp (disch:=omega) [z,u,rowAdvance,controlState,NatCommand.apply,NatCommand.effect,rowIndex,rowDataPtr,drawPtr,
        Function.update_of_ne]
    rw [hz,kn _ (by dsimp [rowSource];omega) (by dsimp [rowTarget];omega) (by dsimp [rowRemaining];omega)]
    rw [registers]
    simp (disch:=omega) [widthPtr,currentWidth,rowSource,rowTarget,rowRemaining,Function.update_of_ne]
  have ix : m.naturals rowIndex=i := (kn _ (by decide) (by decide) (by decide)).trans atRow.index
  have data : m.naturals rowDataPtr=src := (kn _ (by decide) (by decide) (by decide)).trans atRow.source
  have current : m.naturals currentWidth=n := (kn _ (by decide) (by decide) (by decide)).trans width
  refine ⟨z,_, test.trans (setup.trans (row.trans (inc.trans backAt))),
    ⟨rfl,endRow.live,atRow.layout.frame pos preserved,?_,?_,?_,?_,?_,?_⟩,ops⟩
  · simp [z,u,rowAdvance,controlState,NatCommand.apply,NatCommand.effect,ix,endRow.one]
  · simp [z,u,rowAdvance,controlState,NatCommand.apply,NatCommand.effect,data,current,src,n,rowOffset_succ,Nat.add_assoc]
  · simp [z,u,rowAdvance,controlState,NatCommand.apply,NatCommand.effect,endRow.factor,endRow.one]
  · intro k
    change m.fields k.val=_
    rw [frame _ (.inl (by omega)) (by omega)]
    exact atRow.samples k
  · intro k j hj
    change m.fields _=_
    have below := sepAll k
    rw [frame _ (.inl (by omega)) (by omega)]
    exact atRow.coeffs k j hj
  · intro j hj
    change m.fields (dst+j)=_
    rw [partialSample_succ g c i hi,coeff_add,coeff_C_mul]
    by_cases h : j<n
    · rw [vals j h]
      exact congrArg₂ (·+·) (atRow.sum j hj) (congrArg₂ (·*·) (atRow.samples ⟨i,hi⟩) (atRow.coeffs ⟨i,hi⟩ j h))
    · have d := rowWidth_of_lt g i hi
      have zero : (g ⟨i,hi⟩).coeff j=0 := coeff_eq_zero_of_natDegree_lt (by dsimp [n] at h;omega)
      rw [zero,mul_zero,add_zero,frame _ (.inr (by omega)) (by omega)]
      exact atRow.sum j hj

theorem loop_run {F : Type*} [Field F] {r : ℕ} (ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F)
    (P : Program) (e i left : ℕ) (s : State F) (place : Placed P e (loopTape e))
    (atRow : LoopAt ell g c s e i) (count : i+left=r) (pos : 0<ell) (widths : ∀ k : Fin r, (g k).natDegree+1≤ell) :
    ∃ z ticks, DetPath P s z ticks ∧ LoopAt ell g c z (e+22) r ∧
      z.fieldOps=s.fieldOps+2*(rowOffset g 0 r-rowOffset g 0 i) := by
  induction left generalizing s i with
  | zero =>
    have eq : i=r := by omega
    subst i
    let z : State F := {s with pc:=e+22}
    have guard := (loop_sites place).1
    have path : DetPath P s z 1 := by
      apply DetPath.one (by simpa only [atRow.pc] using guard)
      simp [FieldRAM.step,atRow.pc,atRow.live,det_fetch guard,atRow.layout.rank,atRow.index,z]
    have layoutZ : Layout ell g z := atRow.layout.frame pos (fun _ _ => rfl)
    exact ⟨z,1,path,⟨rfl,atRow.live,layoutZ,atRow.index,atRow.source,atRow.scalar,atRow.samples,atRow.coeffs,atRow.sum⟩,by simp [z]⟩
  | succ k ih =>
    have next : i<r := by omega
    obtain ⟨m,n,p,ready,ops⟩ := row_step ell g c P e i s place atRow next pos widths
    obtain ⟨z,t,tail,done,ops'⟩ := ih (i+1) m ready (by omega)
    have mono := rowOffset_mono g 0 (show i+1≤r by omega)
    rw [rowOffset_succ] at mono ops'
    exact ⟨z,_,p.trans tail,done,by omega⟩

end ANTLocal.Ch20.Berlekamp.LocalGenerate
