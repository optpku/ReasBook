/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundClear
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BootControls
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Sampling

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation EDFMachine Machine

def roundCounts : List NatCommand := [.copy totalReg 393,.copy passLimitReg 393]
def dispatchCode : Program :=
  clearCode ++ (sumBodyCode 1509 ++ (bootControlCode 1536 ++
     (controlCode roundCounts ++ [det (.jump detPassAt)])))

private theorem pool_extent {F : Type*} [Field F] (f : F[X]) (ps : List F[X]) (z : State F)
    (pos : 0<f.natDegree) (agenda : BlockAgenda f ps) (pool : FactorPool z (f.natDegree+1) ps)
    (finite : FiniteMemory z) : sampleBase (f.natDegree+1)+f.natDegree≤z.fieldSpace := by
  cases ps with
  | nil =>
    have h : 1=f := by simpa using agenda.product
    simp [←h] at pos
  | cons p ps =>
    have monic := (agenda.positive p (by simp)).1
    have coeff := (pool 0 (by simp)).coefficients p.natDegree (by simp)
    change z.fields (128*(f.natDegree+1)+0*(f.natDegree+1)+p.natDegree)=p.coeff p.natDegree at coeff
    by_contra h
    have zero := finite.fields _ (show z.fieldSpace≤128*(f.natDegree+1)+0*(f.natDegree+1)+p.natDegree by
      dsimp only [sampleBase] at h
      omega)
    rw [coeff,Polynomial.coeff_natDegree,monic.leadingCoeff] at zero
    exact one_ne_zero zero

set_option maxHeartbeats 1200000 in
theorem dispatch_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (c : Fin r → F) (ps : List F[X]) (P : Program) (s : State F)
    (loc : Placed P dispatchAt dispatchCode) (entry : ReadyForSum f g c ps s) (mem : FiniteMemory s)
    (mf : f.Monic) (sf : Squarefree f) (pos : 0<f.natDegree) (hb : ValidBasis f g)
    (agenda : BlockAgenda f ps) :
    ∃ z ticks, DetPath P s z ticks ∧ LiveAt f g z detPassAt 0 ps ∧
      z.naturals passLimitReg=ps.length ∧ SampleLoaded z f.natDegree (samplePolynomial g c) ∧
      z.fieldOps≤s.fieldOps+2*r*f.natDegree := by
  classical
  let w := f.natDegree+1
  obtain ⟨atClear,tail⟩ := placed_append loc
  obtain ⟨atSum,tail⟩ := placed_append tail
  obtain ⟨atBoot,tail⟩ := placed_append tail
  obtain ⟨atCopy,afterCopy⟩ := placed_append tail
  have jump : P[1556]?=some (det (.jump detPassAt)) := afterCopy 0 (by decide)
  have rle := r_le_degree mf sf hb
  have sizes (i : ℕ) (hi : i<r) : rowWidth g i≤f.natDegree := validBasis_row_width mf pos hb i hi
  have wider (i : ℕ) (hi : i<r) : rowWidth g i≤w := (sizes _ hi).trans (Nat.le_succ _)
  obtain ⟨a,pClear,cleared,oc⟩ := clear_run f g c ps P s atClear entry
  obtain ⟨b,pSum,sum,regs,fields,cost,space⟩ := sum_body_run f g c P 1509 a atSum cleared.pc
    cleared.live cleared.basis cleared.draws (rle.trans (Nat.le_succ _)) wider
  obtain ⟨m,pBoot,pc,live,ctl,stored,width,parity,keep,allFields,ops,sp⟩ :=
    boot_control_registers P 1536 b f g atBoot sum.pc sum.live sum.stored
  let u := controlState roundCounts m
  let z : State F := {u with pc:=detPassAt}
  have copy : DetPath P m u 2 := control_run P 1554 _ _ atCopy pc live
  have jumped : DetPath P u z 1 := jump_run P _ jump (by rw [(controlledState_frame roundCounts m).1,pc];rfl) live
  have path := pClear.trans (pSum.trans (pBoot.trans (copy.trans jumped)))
  have finite : FiniteMemory z := finite_after path mem
  have highNat (i : ℕ) (hi : 360 ≤ i) : b.naturals i=a.naturals i :=
    regs i (.inr (by omega)) (.inr (by dsimp only [rowRemaining];omega))
  have n393 : m.naturals 393=ps.length := (keep _ (by decide)).trans ((highNat _ (by decide)).trans cleared.count)
  have unchanged (i : ℕ) (a₁ : i≠totalReg) (a₂ : i≠passLimitReg) : z.naturals i=m.naturals i := by
    simp [z,u,controlState,roundCounts,NatCommand.copy,NatCommand.apply,NatCommand.effect,a₁,a₂]
  have count : z.naturals totalReg=ps.length ∧ z.naturals passLimitReg=ps.length := by
    simp [z,u,controlState,roundCounts,NatCommand.copy,NatCommand.apply,NatCommand.effect,n393,ctl.zero,
      totalReg,passLimitReg,ctlZero]
  have ctrl : AgendaControls z w r (Fintype.card F) 0 ps.length :=
    ⟨(unchanged _ (by decide) (by decide)).trans ctl.stride,(unchanged _ (by decide) (by decide)).trans ctl.common,
      (unchanged _ (by decide) (by decide)).trans ctl.card,(unchanged _ (by decide) (by decide)).trans ctl.pool,
      count.1,(unchanged _ (by decide) (by decide)).trans ctl.done,(unchanged _ (by decide) (by decide)).trans ctl.sizes,
      (unchanged _ (by decide) (by decide)).trans ctl.zero,(unchanged _ (by decide) (by decide)).trans ctl.one⟩
  have basis : BasisStored f g z := by
    refine stored.frame (z:=z) ?_ (fun _ _ => rfl)
    intro i hi
    apply unchanged
    all_goals
      rcases hi with lo|big
      · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
          sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at lo
        dsimp only [totalReg,passLimitReg];omega
      · dsimp only [archivedWidthBase] at big
        dsimp only [totalReg,passLimitReg];omega
  have pool : FactorPool z w ps := by
    intro i hi
    apply (cleared.pool i hi).frame
    · exact (unchanged _ (by dsimp only [widthAddress,totalReg];omega) (by dsimp only [widthAddress,passLimitReg];omega)).trans
        ((keep _ (by dsimp only [widthAddress];omega)).trans (highNat _ (by dsimp only [widthAddress];omega)))
    · intro j hj
      change m.fields _=_
      rw [allFields]
      apply fields
      · right; dsimp only [poolAddress,sampleBase,w]; omega
      · dsimp only [poolAddress,scalarTemp,w];omega
  have gap : GapZero z w := by
    intro i lo hi
    change m.fields i=0
    rw [allFields,fields i (.inl hi) (by dsimp only [w,scalarTemp] at *;omega)]
    exact cleared.gap i lo hi
  have cap : archivedFieldBase w+rowOffset g w r≤maxSpace f.natDegree := by
    have bnd := span_in_work_bound (g:=g) rle wider
    change rowOffset g w r≤w^2 at bnd
    change 512*w*w+rowOffset g w r ≤ 520*w^2
    nlinarith only [bnd,Nat.zero_le (w^2)]
  have extent : z.fieldSpace≤maxSpace f.natDegree := sp.trans_le (space.trans (max_le cleared.space cap))
  have observed : SampleLoaded z f.natDegree (samplePolynomial g c) :=
    ⟨fun i hi => by change m.fields _=_;rw [allFields,←partialSample_final g c];exact sum.accum i (by omega),
      sample_natDegree_lt mf pos hb c,pool_extent f ps z pos agenda pool finite⟩
  have opsBound : rowOffset g w r-w ≤ r*f.natDegree := by
    change w+(∑ i ∈ Finset.range r,rowWidth g i)-w ≤ r*f.natDegree
    rw [Nat.add_sub_cancel_left]
    calc
      _ ≤ ∑ i ∈ Finset.range r,f.natDegree := Finset.sum_le_sum fun i h => sizes i (Finset.mem_range.mp h)
      _ = _ := by simp
  refine ⟨z,_,path,⟨rfl,live,ctrl,basis,pool,gap,(unchanged _ (by decide) (by decide)).trans width,
    (unchanged _ (by decide) (by decide)).trans parity,finite,extent⟩,count.2,observed,?_⟩
  change m.fieldOps≤_
  rw [ops,cost,oc,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 opsBound) _
end ANTLocal.Ch20.Berlekamp.B2Machine
