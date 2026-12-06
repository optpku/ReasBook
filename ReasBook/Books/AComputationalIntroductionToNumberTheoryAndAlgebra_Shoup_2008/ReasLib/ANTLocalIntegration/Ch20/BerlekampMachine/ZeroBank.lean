/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open FieldRAM (nextNat nextField touch)

abbrev zeroPtr := 309
abbrev zeroLen := 310

def zeroCode (entry : ℕ) : Program :=
  deterministic [.branchNatEq zeroLen ctlZero (entry+5) (entry+1),
    .fieldConst zeroPtr 0,.natAdd zeroPtr zeroPtr ctlOne,
    .natSub zeroLen zeroLen ctlOne,.jump entry]

structure ZeroAt {F : Type*} (s : State F) (entry base n : ℕ) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  ptr : s.naturals zeroPtr=base
  len : s.naturals zeroLen=n
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1

private theorem zero_at {F : Type*} [Field F] {P : Program} {s z : State F} {pc : ℕ}
    {op : Instr} (placed : P[pc]?=some (det op)) (h : s.pc=pc)
    (tick : FieldRAM.step (RandomFieldRAM.deterministicCode P) s=z) : DetPath P s z 1 :=
  DetPath.one (h.symm ▸ placed) tick

private theorem zero_cycle {F : Type*} [Field F] (P : Program) (entry base n : ℕ)
    (s : State F) (loc : Placed P entry (zeroCode entry)) (run : ZeroAt s entry base (n+1)) :
    ∃ z, DetPath P s z 5 ∧ ZeroAt z entry (base+1) n ∧
      (∀ i, i≠zeroPtr → i≠zeroLen → z.naturals i=s.naturals i) ∧
      z.fields=Function.update s.fields base 0 ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=max s.fieldSpace (base+1) := by
  let s₁ : State F := {s with pc:=entry+1}
  let s₂ := nextField s₁ base (0:F) [] 0
  let s₃ := nextNat s₂ zeroPtr (base+1)
  let s₄ := nextNat s₃ zeroLen n
  let z : State F := {s₄ with pc:=entry}
  have f₀ : P[entry]?=some (det (.branchNatEq zeroLen ctlZero (entry+5) (entry+1))) := by
    simpa only [Nat.add_zero] using placed_det (i:=0) loc rfl
  have f₁ : P[entry+1]?=some (det (.fieldConst zeroPtr 0)) := placed_det (i:=1) loc rfl
  have f₂ : P[entry+2]?=some (det (.natAdd zeroPtr zeroPtr ctlOne)) := placed_det (i:=2) loc rfl
  have f₃ : P[entry+3]?=some (det (.natSub zeroLen zeroLen ctlOne)) := placed_det (i:=3) loc rfl
  have f₄ : P[entry+4]?=some (det (.jump entry)) := placed_det (i:=4) loc rfl
  have t₀ : DetPath P s s₁ 1 :=
    zero_at f₀ run.pc (by simp [FieldRAM.step,run.live,run.pc,det_fetch f₀,run.len,run.zero,s₁])
  have t₁ : DetPath P s₁ s₂ 1 :=
    zero_at f₁ rfl (by simp [FieldRAM.step,s₂,s₁,run.live,det_fetch f₁,run.ptr])
  have t₂ : DetPath P s₂ s₃ 1 :=
    zero_at f₂ rfl (by simp [FieldRAM.step,s₂,s₁,nextField,touch,run.live,det_fetch f₂,run.ptr,run.one,s₃])
  have t₃ : DetPath P s₃ s₄ 1 :=
    zero_at f₃ rfl (by simp [FieldRAM.step,s₃,s₂,s₁,nextField,touch,nextNat,run.live,det_fetch f₃,run.len,run.one,s₄])
  have t₄ : DetPath P s₄ z 1 :=
    zero_at f₄ rfl (by simp [FieldRAM.step,s₄,s₃,s₂,s₁,nextField,touch,nextNat,run.live,det_fetch f₄,z])
  refine ⟨z,t₀.trans (t₁.trans (t₂.trans (t₃.trans t₄))),?_,?_,rfl,?_,rfl⟩
  · refine ⟨rfl,run.live,?_,?_,?_,?_⟩ <;>
      simp [z,s₄,s₃,s₂,s₁,nextField,touch,nextNat,run.zero,run.one]
  · intro i x y
    simp [z,s₄,s₃,s₂,s₁,nextField,touch,nextNat,Function.update_of_ne,x,y]
  · simp [z,s₄,s₃,s₂,s₁,nextField,touch,nextNat]

theorem zero_run {F : Type*} [Field F] (P : Program) (entry base n : ℕ)
    (s : State F) (loc : Placed P entry (zeroCode entry)) (run : ZeroAt s entry base n) :
    ∃ z, DetPath P s z (5*n+1) ∧ ZeroAt z (entry+5) (base+n) 0 ∧
      (∀ i, i≠zeroPtr → i≠zeroLen → z.naturals i=s.naturals i) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (base+n) ∧
      (∀ i < n, z.fields (base+i)=0) ∧
      (∀ i, (i < base ∨ base+n ≤ i) → z.fields i=s.fields i) := by
  induction n generalizing s base with
  | zero =>
    let z : State F := {s with pc:=entry+5}
    have fetch : P[entry]?=some (det (.branchNatEq zeroLen ctlZero (entry+5) (entry+1))) := by
      simpa only [Nat.add_zero] using placed_det (i:=0) loc rfl
    have path : DetPath P s z 1 := zero_at fetch run.pc
      (by simp [FieldRAM.step,run.live,run.pc,det_fetch fetch,run.len,run.zero,z])
    exact ⟨z,path,⟨rfl,run.live,run.ptr,run.len,run.zero,run.one⟩,fun _ _ _ => rfl,
      rfl,le_max_left _ _,by omega,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨mid,machine,live,nats,cell,ops,space⟩ := zero_cycle P entry base n s loc run
    obtain ⟨z,path,next,keep,cost,extent,cleared,other⟩ := ih (base+1) mid live
    have stop : base+1+n=base+(n+1) := by omega
    refine ⟨z,?_,by simpa only [stop] using next,fun i x y => (keep i x y).trans (nats i x y),
      cost.trans ops,?_,?_,?_⟩
    · rw [show 5*(n+1)+1=5+(5*n+1) by omega]
      exact machine.trans path
    · rw [space,stop] at extent
      exact extent.trans (max_le (max_le (le_max_left _ _) ((by omega : base+1 ≤ base+(n+1)).trans
        (le_max_right _ _))) (le_max_right _ _))
    · intro i hi
      cases i with
      | zero => simpa [cell] using other base (.inl (by omega))
      | succ i =>
        have idx : base+1+i=base+(i+1) := by omega
        rw [←idx]
        exact cleared i (by omega)
    · intro i hi
      rw [other i (by omega),cell,Function.update_of_ne (by omega : i≠base)]

end ANTLocal.Ch20.Berlekamp.Machine
end
