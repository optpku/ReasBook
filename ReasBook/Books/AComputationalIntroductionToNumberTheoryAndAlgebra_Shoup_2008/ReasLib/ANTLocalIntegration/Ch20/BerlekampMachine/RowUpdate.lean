/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisCommon

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open FieldRAM (nextNat nextField touch)

abbrev rowIndex := 311
abbrev rowDataPtr := 312
abbrev drawPtr := 313
abbrev widthPtr := 314
abbrev currentWidth := 315
abbrev rowSource := 316
abbrev rowTarget := 317
abbrev rowRemaining := 318

def rowUpdateCode (entry : ℕ) : Program :=
  deterministic [.branchNatEq rowRemaining ctlZero (entry+7) (entry+1),
    .fieldMul scalarTempReg drawPtr rowSource,.fieldAdd rowTarget rowTarget scalarTempReg,
    .natAdd rowSource rowSource ctlOne,.natAdd rowTarget rowTarget ctlOne,
    .natSub rowRemaining rowRemaining ctlOne,.jump entry]

structure RowAt {F : Type*} (s : State F) (entry src dst factor temp n : ℕ) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  source : s.naturals rowSource=src
  target : s.naturals rowTarget=dst
  factor : s.naturals drawPtr=factor
  temp : s.naturals scalarTempReg=temp
  count : s.naturals rowRemaining=n
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1

-- A row update writes one private product cell and an accumulator cell.
def RowFrame {F : Type*} (s z : State F) : Prop :=
  ∀ i, i≠rowSource → i≠rowTarget → i≠rowRemaining → z.naturals i=s.naturals i

theorem RowFrame.trans {F : Type*} {s m z : State F} (a : RowFrame s m) (b : RowFrame m z) :
    RowFrame s z :=
  fun i x y h => (b i x y h).trans (a i x y h)

private theorem instr_at {F : Type*} [Field F] {P : Program} {s z : State F} {pc : ℕ}
    {op : Instr} (placed : P[pc]?=some (det op)) (h : s.pc=pc)
    (tick : FieldRAM.step (RandomFieldRAM.deterministicCode P) s=z) : DetPath P s z 1 :=
  DetPath.one (h.symm ▸ placed) tick

private theorem row_cycle {F : Type*} [Field F] (P : Program) (entry src dst factor temp n : ℕ)
    (s : State F) (loc : Placed P entry (rowUpdateCode entry))
    (run : RowAt s entry src dst factor temp (n+1)) (apart : dst≠temp) :
    ∃ z, DetPath P s z 7 ∧ RowAt z entry (src+1) (dst+1) factor temp n ∧ RowFrame s z ∧
      z.fields=Function.update (Function.update s.fields temp (s.fields factor*s.fields src))
        dst (s.fields dst+s.fields factor*s.fields src) ∧ z.fieldOps=s.fieldOps+2 ∧
      z.fieldSpace=max s.fieldSpace (max (src+1) (max (dst+1) (max (factor+1) (temp+1)))) := by
  let s₁ : State F := {s with pc:=entry+1}
  let s₂ := nextField s₁ temp (s.fields factor*s.fields src) [factor,src] 1
  let s₃ := nextField s₂ dst (s.fields dst+s.fields factor*s.fields src) [dst,temp] 1
  let s₄ := nextNat s₃ rowSource (src+1)
  let s₅ := nextNat s₄ rowTarget (dst+1)
  let s₆ := nextNat s₅ rowRemaining n
  let z : State F := {s₆ with pc:=entry}
  have f₀ : P[entry]?=some (det (.branchNatEq rowRemaining ctlZero (entry+7) (entry+1))) := by
    simpa only [Nat.add_zero] using placed_det (i:=0) loc rfl
  have f₁ : P[entry+1]?=some (det (.fieldMul scalarTempReg drawPtr rowSource)) := placed_det (i:=1) loc rfl
  have f₂ : P[entry+2]?=some (det (.fieldAdd rowTarget rowTarget scalarTempReg)) := placed_det (i:=2) loc rfl
  have f₃ : P[entry+3]?=some (det (.natAdd rowSource rowSource ctlOne)) := placed_det (i:=3) loc rfl
  have f₄ : P[entry+4]?=some (det (.natAdd rowTarget rowTarget ctlOne)) := placed_det (i:=4) loc rfl
  have f₅ : P[entry+5]?=some (det (.natSub rowRemaining rowRemaining ctlOne)) := placed_det (i:=5) loc rfl
  have f₆ : P[entry+6]?=some (det (.jump entry)) := placed_det (i:=6) loc rfl
  have t₀ : DetPath P s s₁ 1 :=
    instr_at f₀ run.pc (by simp [FieldRAM.step,run.live,run.pc,det_fetch f₀,run.zero,run.count,s₁])
  have t₁ : DetPath P s₁ s₂ 1 :=
    instr_at f₁ rfl (by simp [FieldRAM.step,s₂,s₁,run.live,det_fetch f₁,run.source,run.factor,run.temp])
  have t₂ : DetPath P s₂ s₃ 1 :=
    instr_at f₂ rfl (by simp [FieldRAM.step,s₃,s₂,s₁,nextField,touch,run.live,det_fetch f₂,
      run.target,run.temp,apart,add_assoc])
  have t₃ : DetPath P s₃ s₄ 1 :=
    instr_at f₃ rfl (by simp [FieldRAM.step,s₄,s₃,s₂,s₁,nextField,touch,run.live,det_fetch f₃,run.source,run.one])
  have t₄ : DetPath P s₄ s₅ 1 :=
    instr_at f₄ rfl (by simp [FieldRAM.step,s₅,s₄,s₃,s₂,s₁,nextField,touch,nextNat,run.live,det_fetch f₄,
      run.target,run.one])
  have t₅ : DetPath P s₅ s₆ 1 :=
    instr_at f₅ rfl (by simp [FieldRAM.step,s₆,s₅,s₄,s₃,s₂,s₁,nextField,touch,nextNat,run.live,det_fetch f₅,
      run.count,run.one])
  have t₆ : DetPath P s₆ z 1 :=
    instr_at f₆ rfl (by simp [FieldRAM.step,z,s₆,s₅,s₄,s₃,s₂,s₁,nextField,touch,nextNat,run.live,det_fetch f₆])
  refine ⟨z,t₀.trans (t₁.trans (t₂.trans (t₃.trans (t₄.trans (t₅.trans t₆))))),?_,?_,rfl,?_,?_⟩
  · refine ⟨rfl,run.live,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [z,s₆,s₅,s₄,s₃,s₂,s₁,nextField,touch,nextNat,run.factor,run.temp,run.zero,run.one]
  · intro i a b c
    simp [z,s₆,s₅,s₄,s₃,s₂,s₁,nextField,touch,nextNat,Function.update_of_ne,a,b,c]
  · simp [z,s₆,s₅,s₄,s₃,s₂,s₁,nextField,touch,nextNat,Nat.add_assoc]
  · simp [z,s₆,s₅,s₄,s₃,s₂,s₁,nextField,touch,nextNat,max_assoc,max_left_comm,max_comm]

theorem row_update_run {F : Type*} [Field F] (P : Program) (entry src dst factor temp n : ℕ)
    (s : State F) (loc : Placed P entry (rowUpdateCode entry))
    (run : RowAt s entry src dst factor temp n)
    (apart : src+n≤dst ∨ dst+n≤src)
    (factorDst : factor < dst ∨ dst+n ≤ factor)
    (tempDst : temp < dst ∨ dst+n ≤ temp)
    (tempSrc : temp < src ∨ src+n ≤ temp) (tempFactor : temp≠factor) :
    ∃ z, DetPath P s z (7*n+1) ∧ RowAt z (entry+7) (src+n) (dst+n) factor temp 0 ∧ RowFrame s z ∧
      z.fieldOps=s.fieldOps+2*n ∧
      z.fieldSpace ≤ max s.fieldSpace (max (src+n) (max (dst+n) (max (factor+1) (temp+1)))) ∧
      (∀ i < n, z.fields (dst+i)=s.fields (dst+i)+s.fields factor*s.fields (src+i)) ∧
      (∀ i, (i < dst ∨ dst+n ≤ i) → i≠temp → z.fields i=s.fields i) := by
  induction n generalizing s src dst with
  | zero =>
    let z : State F := {s with pc:=entry+7}
    have fetch : P[entry]?=some (det (.branchNatEq rowRemaining ctlZero (entry+7) (entry+1))) := by
      simpa only [Nat.add_zero] using placed_det (i:=0) loc rfl
    have path : DetPath P s z 1 := instr_at fetch run.pc
      (by simp [FieldRAM.step,run.live,run.pc,det_fetch fetch,run.count,run.zero,z])
    exact ⟨z,path,⟨rfl,run.live,run.source,run.target,run.factor,run.temp,run.count,run.zero,run.one⟩,
      fun _ _ _ _ => rfl,rfl,le_max_left _ _,by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    have neq : dst≠temp := by omega
    obtain ⟨m,first,active,keep,cell,ops,space⟩ := row_cycle P entry src dst factor temp n s loc run neq
    obtain ⟨z,rest,finished,keepz,opsz,spacez,answer,frame⟩ :=
      ih (src+1) (dst+1) m active (by omega) (by omega) (by omega) (by omega)
    have sstop : src+1+n=src+(n+1) := by omega
    have dstop : dst+1+n=dst+(n+1) := by omega
    refine ⟨z,?_,by simpa only [sstop,dstop] using finished,keep.trans keepz,?_,?_,?_,?_⟩
    · rw [show 7*(n+1)+1=7+(7*n+1) by omega]
      exact first.trans rest
    · rw [opsz,ops]
      omega
    · rw [space,sstop,dstop] at spacez
      exact spacez.trans (max_le (max_le (le_max_left _ _) (by
        apply (max_le ?_ ?_).trans (le_max_right _ _)
        · exact (show src+1 ≤ src+(n+1) by omega).trans (le_max_left _ _)
        · exact (max_le ((show dst+1 ≤ dst+(n+1) by omega).trans (le_max_left _ _))
            (le_max_right _ _)).trans (le_max_right _ _))) (le_max_right _ _))
    · intro i hi
      cases i with
      | zero => simpa [cell] using frame dst (.inl (by omega)) neq
      | succ i =>
        have hs : src+1+i=src+(i+1) := by omega
        have hd : dst+1+i=dst+(i+1) := by omega
        rw [←hd,answer i (by omega),hs,hd,cell]
        simp (disch := omega) [Function.update_of_ne]
    · intro i outside iTemp
      rw [frame i (by omega) iTemp,cell,Function.update_of_ne (by omega : i≠dst),
        Function.update_of_ne iTemp]

end ANTLocal.Ch20.Berlekamp.Machine
end
