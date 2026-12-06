/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PrepareBlock
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SplitDrift

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

def incrementCursor : List NatCommand := [.add doneReg doneReg ctlOne]

def commitCode (entry next : ℕ) : Program :=
  replaceCode entry (entry+33) ++ (controlCode incrementCursor ++ [det (.jump next)])

theorem commitCode_length (entry next : ℕ) : (commitCode entry next).length=35 := rfl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def trialLeft (v p : F[X]) : F[X] := monicGCD ((splitter F).comp v) p

def Proper (v p : F[X]) : Prop :=
  0 < (trialLeft v p).natDegree ∧ 0 < (p/trialLeft v p).natDegree

noncomputable def firstPiece (v p : F[X]) : F[X] := by
  classical
  exact if Proper v p then trialLeft v p else p

noncomputable def extraPiece (v p : F[X]) : List F[X] := by
  classical
  exact if Proper v p then [p/trialLeft v p] else []

theorem replaceTodo_pieces (v p : F[X]) (tail : List F[X]) :
    replaceTodo p (trialLeft v p) (p/trialLeft v p) tail =
      firstPiece v p::(tail++extraPiece v p) := by
  classical
  by_cases good : Proper v p
  · simp [firstPiece,extraPiece,replaceTodo,good,show 0 < (trialLeft v p).natDegree ∧
      0 < (p/trialLeft v p).natDegree from good]
  · have bad : ¬(0 < (trialLeft v p).natDegree ∧ 0 < (p/trialLeft v p).natDegree) := good
    simp [firstPiece,extraPiece,replaceTodo,good,bad]

theorem agenda_pieces {f v p : F[X]} {finished tail : List F[X]}
    (h : BlockAgenda f (finished++p::tail)) :
    BlockAgenda f ((finished++[firstPiece v p])++(tail++extraPiece v p)) := by
  have active : p∈finished++p::tail := by simp
  obtain ⟨a,b,eq,_⟩ := split_outputs (h.positive p active).1 ((splitter F).comp v)
  by_cases good : Proper v p
  · have next := h.split eq ⟨a,good.1⟩ ⟨b,good.2⟩
    simpa [firstPiece,extraPiece,good,List.append_assoc,trialLeft] using next
  · simpa [firstPiece,extraPiece,good,List.append_assoc] using h

structure SplitReturned (f : F[X]) {r : ℕ} (g : Fin r → F[X]) (s : State F)
    (entry limit : ℕ) (finished tail : List F[X]) (p v : F[X]) : Prop where
  ready : LiveAt f g s entry finished.length (finished++p::tail)
  passLimit : s.naturals passLimitReg=limit
  curWidth : s.naturals currentWidthReg=p.natDegree+1
  leftDegree : s.naturals 8=(trialLeft v p).natDegree
  leftCoeffs : ∀ j < (trialLeft v p).natDegree+1, s.fields j=(trialLeft v p).coeff j
  rightCoeffs : ∀ j < (p/trialLeft v p).natDegree+1,
    s.fields (10*p.natDegree+2+((trialLeft v p).natDegree+j))=(p/trialLeft v p).coeff j
  sample : SampleLoaded s f.natDegree v

theorem commit_run {r : ℕ} (P : Program) (entry pass limit : ℕ) (s : State F)
    (f : F[X]) (g : Fin r → F[X]) (finished tail : List F[X]) (p v : F[X])
    (loc : Placed P entry (commitCode entry pass))
    (input : SplitReturned f g s entry limit finished tail p v)
    (agenda : BlockAgenda f (finished++p::tail)) :
    let out := (finished++[firstPiece v p])++(tail++extraPiece v p)
    ∃ ticks z, DetPath P s z ticks ∧ LiveAt f g z pass (finished++[firstPiece v p]).length out ∧
      z.naturals passLimitReg=limit ∧ SampleLoaded z f.natDegree v ∧ z.fieldOps=s.fieldOps := by
  let W := f.natDegree+1
  let a := trialLeft v p
  let b := p/a
  let out := (finished++[firstPiece v p])++(tail++extraPiece v p)
  have source : p∈finished++p::tail := by simp
  obtain ⟨_,_,_,degree⟩ := split_outputs (agenda.positive p source).1 ((splitter F).comp v)
  have eqD : a.natDegree+b.natDegree=p.natDegree := degree
  have leD : a.natDegree ≤ p.natDegree := by omega
  have rightD : b.natDegree=p.natDegree-a.natDegree := by omega
  obtain ⟨replace,rest⟩ := placed_append loc
  obtain ⟨update,returnTo⟩ := placed_append rest
  have bumpSite : Placed P (entry+33) (controlCode incrementCursor) := update
  have backSite : P[entry+34]?=some (det (.jump pass)) := by
    have h : Placed P (entry+34) [det (.jump pass)] := returnTo
    simpa using h 0 (by simp)
  obtain ⟨m,path,mPc,mLive,mOps,mSpace,mControl,mPool,mGap,mWidth,field,nat⟩ :=
    replace_run_framed P entry (entry+33) W r (Fintype.card F)
      (Nat.log 2 (Fintype.card F)) s finished tail p a b replace input.ready.here input.ready.live
      input.ready.controls input.ready.pool input.ready.gap input.ready.width input.curWidth
      input.leftDegree leD rightD input.leftCoeffs input.rightCoeffs
  have moved : finished++replaceTodo p a b tail=out := by
    rw [replaceTodo_pieces]
    simp only [out,List.append_assoc,List.singleton_append]
  rw [moved] at mControl mPool
  let n := controlState incrementCursor m
  let z : State F := {n with pc:=pass}
  have inc : DetPath P m n 1 := control_run P _ _ _ bumpSite mPc mLive
  have nPc : n.pc=entry+34 := by change m.pc+1=entry+34; rw [mPc]
  have back : DetPath P n z 1 := jump_run P n backSite nPc mLive
  have physical := path.trans (inc.trans back)
  have zRegs : AgendaControls z W r (Fintype.card F) (finished++[firstPiece v p]).length out.length := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [z,n,controlState,incrementCursor,NatCommand.apply,NatCommand.effect,mControl.stride,
        mControl.common,mControl.card,mControl.pool,mControl.total,mControl.done,mControl.sizes,mControl.zero,mControl.one]
  have keepM (i : ℕ) (guard : i ≠ doneReg) : z.naturals i=m.naturals i := by
    simp [z,n,controlState,incrementCursor,NatCommand.apply,NatCommand.effect,Function.update_of_ne,guard]
  have outsideHigh (i : ℕ) (inArch : archivedWidthBase W r ≤ i) :
      z.naturals i=s.naturals i := by
    rw [keepM _ (by dsimp only [doneReg,archivedWidthBase] at *; omega)]
    have left := archiveNat_after_pool f.natDegree r finished.length
      ((Nat.le_add_right _ _).trans (by simpa using agenda.slotCount))
    have right := archiveNat_after_pool f.natDegree r (finished++p::tail).length agenda.slotCount
    apply nat _ (by dsimp only [archivedWidthBase] at inArch; omega)
    · exact ne_of_gt (left.trans_le inArch)
    · exact ne_of_gt (right.trans_le inArch)
  have keepSmall (i : ℕ) (lo : 260 ≤ i) (hi : i < 10000) : z.naturals i=s.naturals i := by
    rw [keepM _ (by dsimp only [doneReg]; omega)]
    apply nat _ lo <;> (dsimp only [widthAddress];omega)
  have zBasis : BasisStored f g z := by
    apply input.ready.basis.frame
    · intro i hi
      rcases hi with low|high
      · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
          sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at low
        rcases low with h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
        all_goals
          first
          | apply keepSmall <;> decide
          | exact zRegs.zero.trans input.ready.controls.zero.symm
          | exact zRegs.one.trans input.ready.controls.one.symm
      · exact outsideHigh i high
    · intro i hi
      exact field i (.inr ((archive_after_pool _ _ agenda.slotCount).trans hi))
  have zPool : FactorPool z W out := by
    intro i hi
    exact (mPool i hi).frame (keepM _ (by dsimp only [doneReg,widthAddress];omega)) (fun _ _ => rfl)
  have zSample : SampleLoaded z f.natDegree v := by
    refine ⟨?_,input.sample.reduced,input.sample.extent.trans (space_after physical)⟩
    intro i hi
    refine (field _ (.inl ?_)).trans (input.sample.values i hi)
    dsimp only [W,sampleBase]
    omega
  have zSpace : z.fieldSpace ≤ maxSpace f.natDegree :=
    mSpace.trans (max_le input.ready.space (poolBelowBudget agenda))
  have parity : z.naturals parityReg=Fintype.card F%2 :=
    (keepSmall _ (by decide) (by decide)).trans input.ready.parity
  exact ⟨_,z,physical,⟨rfl,mLive,zRegs,zBasis,zPool,mGap,
    (keepM _ (by decide)).trans mWidth,parity,finite_after physical input.ready.memory,zSpace⟩,
    (keepSmall _ (by decide) (by decide)).trans input.passLimit,zSample,mOps⟩

end ANTLocal.Ch20.Berlekamp.B2Machine
end
