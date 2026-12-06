/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Width
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TraceInterface
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SlotFrame

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation
open ANTLocal.Ch20.EqualDegreeOutput

def chooseSlot : List NatCommand :=
  [.add temporaryIndexReg sizesReg doneReg,.load currentWidthReg temporaryIndexReg,
   .mul currentAddrReg doneReg strideReg,.add currentAddrReg poolReg currentAddrReg,
   .add widthLimitReg commonReg ctlOne]

def dispatchCode (entry finish run : ℕ) : Program :=
  [det (.branchNatEq doneReg totalReg finish (entry+1))] ++ controlCode chooseSlot ++
  [det (.branchNatEq currentWidthReg widthLimitReg (entry+7) run),
   det (.natAdd doneReg doneReg ctlOne),det (.jump entry)]

theorem dispatchCode_length (entry finish run : ℕ) :
    (dispatchCode entry finish run).length=9 := rfl

structure SlotControls {F : Type*} (s : State F) (W done d : ℕ) : Prop where
  address : s.naturals currentAddrReg=poolAddress W done
  width : s.naturals currentWidthReg=d+1

theorem chosen_frame {F : Type*} (s : State F) (i : ℕ)
    (outside : i ≠ temporaryIndexReg ∧ i ≠ currentWidthReg ∧ i ≠ currentAddrReg ∧ i ≠ widthLimitReg) :
    (controlState chooseSlot s).naturals i=s.naturals i := by
  simp [controlState,chooseSlot,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
    outside.1,outside.2.1,outside.2.2.1,outside.2.2.2]

theorem AgendaControls.transport {F : Type*} {s z : State F} {W k q done total : ℕ}
    (a : AgendaControls s W k q done total)
    (kept : ∀ r ∈ [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne],
      z.naturals r=s.naturals r) :
    AgendaControls z W k q done total := by
  exact ⟨(kept _ (by decide)).trans a.stride,(kept _ (by decide)).trans a.common,
    (kept _ (by decide)).trans a.card,(kept _ (by decide)).trans a.pool,
    (kept _ (by decide)).trans a.total,(kept _ (by decide)).trans a.done,
    (kept _ (by decide)).trans a.sizes,(kept _ (by decide)).trans a.zero,(kept _ (by decide)).trans a.one⟩

def copySetup : List NatCommand :=
  [.copy moveSrc currentAddrReg,.constant moveDst 0,.copy moveCount currentWidthReg]

def clearSetup : List NatCommand :=
  [.constant moveSrc 64,.mul moveSrc moveSrc strideReg,.copy moveDst currentWidthReg,
   .constant moveCount 11,.sub 120 currentWidthReg ctlOne,
   .mul moveCount moveCount 120,.constant 130 3,.add moveCount moveCount 130]

def drawSetup : List NatCommand :=
  [.copy 121 currentWidthReg,.constant 124 1,.constant 130 0,
   .constant 122 4,.mul 122 122 120,.add 122 122 124,
   .constant 123 3,.mul 123 123 120,.add 123 123 124,
   .constant 129 6,.mul 129 129 120,.add 129 129 124,
   .copy 61 121,.add 60 61 120,.constant 62 0,.mul 131 binaryWidthReg commonReg]

def prepareCode (entry : ℕ) : Program :=
  controlCode copySetup ++ deterministic (moveCode (entry+3)) ++
  controlCode clearSetup ++ deterministic (moveCode (entry+17)) ++ controlCode drawSetup

theorem prepareCode_length (entry : ℕ) : (prepareCode entry).length=39 := rfl

def preparationTicks (d : ℕ) : ℕ := 3+(6*(d+1)+1)+8+(6*(11*d+3)+1)+16

structure PreparedTrial {F : Type*} [Field F] (s z : State F) (entry W d : ℕ)
    (f : F[X]) (k w : ℕ) : Prop where
  pc : z.pc=entry+39
  running : z.status=.running
  ports : TracePorts z d
  traceCount : z.naturals 131=w*k
  drawBase : z.naturals 61=d+1
  drawLimit : z.naturals 60=(d+1)+d
  drawZero : z.naturals 62=0
  coefficients : ∀ i < d+1, z.fields i=f.coeff i
  cleared : ∀ i, d+1 ≤ i → i < 12*d+4 → z.fields i=0
  regs : ∀ i, 132 ≤ i → i ≠ moveSrc → i ≠ moveDst → i ≠ moveCount → z.naturals i=s.naturals i
  external : ∀ i, 12*d+4 ≤ i → z.fields i=s.fields i
  charge : z.fieldOps=s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (max (poolAddress W (s.naturals doneReg)+(d+1)) (80*W))

set_option maxHeartbeats 2200000 in
theorem prepare_run {F : Type*} [Field F] (P : Program) (entry W k q done total w : ℕ)
    (s : State F) (f : F[X]) (loc : Placed P entry (prepareCode entry))
    (pc : s.pc=entry) (live : s.status=.running)
    (controls : AgendaControls s W k q done total)
    (width : s.naturals binaryWidthReg=w) (selected : SlotControls s W done f.natDegree)
    (stored : FactorSlot s W done f) (emptyGap : GapZero s W) :
    ∃ out, DetPath P s out (preparationTicks f.natDegree) ∧
      PreparedTrial s out entry W f.natDegree f k w := by
  let d := f.natDegree
  let A := poolAddress W done
  have fits : d+1≤W := stored.span
  have gap : 12*d+4 ≤ 64*W := by omega
  have pool : 128*W≤A := Nat.le_add_right _ _
  simp only [prepareCode,List.append_assoc] at loc
  obtain ⟨one,tail⟩ := placed_append loc
  obtain ⟨copy,tail⟩ := placed_append tail
  obtain ⟨two,tail⟩ := placed_append tail
  obtain ⟨clear,three⟩ := placed_append tail
  let a := controlState copySetup s
  have pathA : DetPath P s a 3 := control_run P _ _ _ one pc live
  have moveA : MoveAt a (entry+3) A 0 (d+1) := by
    refine ⟨?_,live,?_,?_,?_,?_,?_⟩ <;>
      simp [a,controlState,copySetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        pc,controls.zero,controls.one,selected.address,selected.width,d,A,Nat.add_assoc]
  obtain ⟨b,pathB,returnB,keepB,costB,spaceB,coeffB,fieldB⟩ :=
    move_run P (entry+3) A 0 (d+1) a copy moveA (.inr (by omega))
  have bMem (i : ℕ) (x : i ≠ moveSrc) (y : i ≠ moveDst) (z : i ≠ moveCount) :
      b.naturals i=s.naturals i := by
    rw [keepB _ x y z]
    simp [a,controlState,copySetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      Function.update_of_ne,x,y,z]
  have bW : b.naturals strideReg=W :=
    (bMem _ (by decide) (by decide) (by decide)).trans controls.stride
  have bWidth : b.naturals currentWidthReg=d+1 :=
    (bMem _ (by decide) (by decide) (by decide)).trans selected.width
  let c := controlState clearSetup b
  have locC : Placed P (entry+9) (controlCode clearSetup) := two
  have bPC : b.pc=entry+9 := returnB.pc
  have pathC : DetPath P b c 8 := control_run P _ _ _ locC bPC returnB.running
  have moveC : MoveAt c (entry+17) (64*W) (d+1) (11*d+3) := by
    refine ⟨?_,returnB.running,?_,?_,?_,?_,?_⟩ <;>
      simp [c,controlState,clearSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        returnB.pc,returnB.zero,returnB.one,bWidth,bW,Nat.add_assoc]
  obtain ⟨z,pathD,returnD,keepD,costD,spaceD,cleared,fieldD⟩ :=
    move_run P (entry+17) (64*W) (d+1) (11*d+3) c clear moveC (.inr (by omega))
  have zNat (i : ℕ) (x : i ≠ moveSrc) (y : i ≠ moveDst) (zz : i ≠ moveCount)
      (r : i ≠ 120) (t : i ≠ 130) : z.naturals i=s.naturals i := by
    rw [keepD _ x y zz,←bMem i x y zz]
    simp [c,controlState,clearSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      Function.update_of_ne,x,y,zz,r,t]
  have degree : z.naturals 120=d := by
    rw [keepD _ (by decide) (by decide) (by decide)]
    simp [c,controlState,clearSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,returnB.one,bWidth]
  have zWidth' : z.naturals currentWidthReg=d+1 :=
    (zNat _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans selected.width
  have zCommon : z.naturals commonReg=k :=
    (zNat _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans controls.common
  have zBin : z.naturals binaryWidthReg=w :=
    (zNat _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans width
  let out := controlState drawSetup z
  have locE : Placed P (entry+23) (controlCode drawSetup) := three
  have zPC : z.pc=entry+23 := by simpa [Nat.add_assoc] using returnD.pc
  have pathE : DetPath P z out 16 := control_run P _ _ _ locE zPC returnD.running
  have endPC : out.pc=entry+39 := by
    rw [(controlledState_frame drawSetup z).1,returnD.pc]
    rfl
  have ports : TracePorts out d := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [out,controlState,drawSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        degree,zWidth',returnD.zero]
  refine ⟨out,?_,⟨endPC,returnD.running,ports,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [preparationTicks,←Nat.add_assoc] using pathA.trans (pathB.trans (pathC.trans (pathD.trans pathE)))
  · simp [out,controlState,drawSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,zBin,zCommon]
  · change out.naturals 61=d+1
    simp [out,controlState,drawSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,zWidth',returnD.zero]
  · change out.naturals 60=d+1+d
    simp [out,controlState,drawSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      zWidth',degree,returnD.zero]
  · simp [out,controlState,drawSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect]
  · intro i hi
    change z.fields i=f.coeff i
    rw [fieldD i (.inl hi)]
    change b.fields i=f.coeff i
    have got := (coeffB i hi).trans (stored.coefficients i hi)
    simpa only [Nat.zero_add] using got
  · intro i lo hi
    have fit : i-(d+1) < 11*d+3 := by omega
    have equal : d+1+(i-(d+1))=i := by omega
    change z.fields i=0
    rw [←equal,cleared _ fit]
    change b.fields (64*W+(i-(d+1)))=0
    rw [fieldB _ (.inr (by omega))]
    exact emptyGap _ (by omega) (by omega)
  · intro i lo x y zz
    have unchanged : out.naturals i=z.naturals i := by
      simp (disch := omega) [out,controlState,drawSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect]
    rw [unchanged]
    exact zNat i x y zz (by omega) (by omega)
  · intro i hi
    change z.fields i=s.fields i
    rw [fieldD i (.inr (by omega))]
    exact fieldB i (.inr (by omega))
  · exact costD.trans costB
  · change z.fieldSpace≤_
    change z.fieldSpace ≤ max b.fieldSpace (max (64*W+(11*d+3)) (d+1+(11*d+3))) at spaceD
    change b.fieldSpace ≤ max s.fieldSpace (max (A+(d+1)) (0+(d+1))) at spaceB
    rw [controls.done]
    exact spaceD.trans (max_le
      (spaceB.trans (max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_right _ _))
        ((show 0+(d+1) ≤ 80*W by omega).trans ((le_max_right _ _).trans (le_max_right _ _))))))
      (max_le ((show 64*W+(11*d+3) ≤ 80*W by omega).trans ((le_max_right _ _).trans (le_max_right _ _)))
         ((show d+1+(11*d+3) ≤ 80*W by omega).trans ((le_max_right _ _).trans (le_max_right _ _)))))

end ANTLocal.Ch20.EDFMachine
end
