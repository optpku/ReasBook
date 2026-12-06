/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Tape
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisInput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PairLaw

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F]

theorem r_from_agenda {r : ℕ} {f : F[X]} {g : Fin r → F[X]} {parts : List F[X]}
    [DecidableEq F] (h : BlockAgenda f parts) (mf : f.Monic) (sf : Squarefree f)
    (hb : ValidBasis f g) : parts.length ≤ r := by
  rw [basis_factor_count mf sf hb]
  exact h.slotCount_normalized

theorem r_positive {r : ℕ} {f : F[X]} {g : Fin r → F[X]} [DecidableEq F]
    (mf : f.Monic) (sf : Squarefree f) (hb : ValidBasis f g) (pos : 0 < f.natDegree) :
    0 < r := r_from_agenda (BlockAgenda.initial mf pos) mf sf hb

theorem r_le_degree {r : ℕ} {f : F[X]} {g : Fin r → F[X]} [DecidableEq F]
    (mf : f.Monic) (sf : Squarefree f) (hb : ValidBasis f g) :
    r ≤ f.natDegree := by
  rw [basis_factor_count mf sf hb]
  obtain ⟨p,prod,good,_,_,_⟩ := normalized_family f mf sf
  have h : BlockAgenda f (List.ofFn p) :=
    ⟨by simpa only [List.prod_ofFn] using prod,by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact ⟨(good i).1,(good i).2.natDegree_pos⟩⟩
  simpa using h.slotCount

theorem start_run {r : ℕ} {f : F[X]} {g : Fin r → F[X]}
    [DecidableEq F] (mf : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hb : ValidBasis f g) :
    ∃ ticks s, countedRandomRun b2Tape (b2Input f g) ticks=PMF.pure (s,0) ∧
      LiveAt f g s headAt 0 [f] ∧ s.fieldOps=0 := by
  have le := r_le_degree mf sf hb
  have widths (i : ℕ) (hi : i < r) : rowWidth g i ≤ f.natDegree+1 :=
    (validBasis_row_width mf pos hb i hi).trans (Nat.le_succ _)
  obtain ⟨a,tick,started,pc,go,basis,pool,gap,zero,space⟩ :=
    basis_init_run f g b2Tape b2Tape_sites.input le widths
  have bound : a.fieldSpace ≤ maxSpace f.natDegree :=
    space.trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨s,ran,spent,ready⟩ := boot_control_run b2Tape bootAt a f g b2Tape_sites.boot pc go basis
    pool gap (finite_after started (FiniteMemory.initial _)) bound
  refine ⟨tick+(14+(4*Nat.log 2 (Fintype.card F)+1)),s,?_,ready,spent.trans zero⟩
  rw [←ANTLocal.Ch20.EDFAccounting.countedPrefix_initial]
  exact (started.trans ran).counted 0

theorem sampled_pass {r : ℕ} {f : F[X]} {g : Fin r → F[X]} {s : State F}
    {n done : ℕ} {parts : List F[X]}
    [DecidableEq F] (mf : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hb : ValidBasis f g)
    (h : LiveAt f g s headAt done parts) (more : parts.length < r) :
    ∃ (ticks : ℕ) (out : (Fin r→F) → State F),
      0 < ticks ∧ continueCountedKernel b2Tape ticks (s,n)=
        (PMF.uniformOfFintype (Fin r→F)).map (fun a => (out a,n+r)) ∧
      ∀ a, LiveAt f g (out a) passAt 0 parts ∧ (out a).naturals passLimitReg=parts.length ∧
        SampleLoaded (out a) f.natDegree (samplePolynomial g a) ∧
        (out a).fieldOps=s.fieldOps+2*(rowOffset g (f.natDegree+1) r-(f.natDegree+1)) := by
  let W := f.natDegree+1
  let width : ∀ i < r, rowWidth g i ≤ W := fun i hi => (validBasis_row_width mf pos hb i hi).trans (Nat.le_succ _)
  have rle := r_le_degree mf sf hb
  have rpos := r_positive mf sf hb pos
  obtain ⟨a,ran,handed,lim,ops⟩ :=
    head_to_sample b2Tape headAt finishAt done f g s parts b2Tape_sites.head h more
  obtain ⟨out,law,results⟩ :=
    basis_sample_run f g b2Tape drawAt n a b2Tape_sites.draw handed.here handed.live
      handed.basis (rle.trans (Nat.le_succ _)) width
  have joint : continueCountedKernel b2Tape (3+basisSampleTicks f g) (s,n) =
      (PMF.uniformOfFintype (Fin r→F)).map (fun c => (out c,n+r)) := by
    rw [continuation_add,ran.counted,PMF.pure_bind,law]
  refine ⟨3+basisSampleTicks f g,out,by omega,joint,?_⟩
  intro c
  let z := out c
  have info := results c
  have below : archivedFieldBase W + rowOffset g W r ≤ maxSpace f.natDegree := by
    have cap := span_in_work_bound (g:=g) rle width
    change rowOffset g W r ≤ W^2 at cap
    dsimp only [archivedFieldBase,maxSpace]
    change 512*W*W+rowOffset g W r ≤ 520*W^2
    nlinarith only [cap,Nat.zero_le (W^2)]
  have space : z.fieldSpace ≤ maxSpace f.natDegree :=
    info.space.trans (max_le handed.space below)
  have frameNat (i : ℕ) (a₁ : i < 60 ∨ 64 < i) (a₂ : i < zeroPtr ∨ rowRemaining < i) :
      z.naturals i=a.naturals i := info.registers i a₁ a₂
  have highNat (i : ℕ) (lo : 350 ≤ i) : z.naturals i=a.naturals i := by
    apply frameNat _ (.inr (by omega)) (.inr _)
    dsimp only [rowRemaining]
    omega
  have regs : AgendaControls z W r (Fintype.card F) 0 parts.length := by
    apply handed.controls.transport
    intro i hi
    simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
      List.mem_cons,List.not_mem_nil,or_false] at hi
    apply frameNat i
    · omega
    · left
      dsimp only [zeroPtr]
      omega
  have frameFields (i : ℕ) (lo : 128*W ≤ i) : z.fields i=a.fields i := by
    apply info.frame i
    · right
      dsimp only [sampleBase]
      omega
    · right
      dsimp only [drawBase]
      omega
    · dsimp only [scalarTemp]
      omega
  have keepPool : FactorPool z W parts := by
    intro i hi
    exact (handed.pool i hi).frame (highNat _ (by dsimp only [widthAddress];omega))
      (fun j _ => frameFields _ (by dsimp only [poolAddress];omega))
  have gap : GapZero z W := by
    intro i lo hi
    rw [info.frame i (.inl (by exact hi)) (.inl (by dsimp only [drawBase];omega))
      (by dsimp only [scalarTemp];omega)]
    exact handed.gap i lo hi
  have memory : FiniteMemory z := by
    apply FiniteMemory.countedAdvance b2Tape (basisSampleTicks f g) (p:=PMF.pure (a,n)) (z:=(z,n+r))
    · intro u hu
      have e : u=(a,n) := by simpa using hu
      rw [e]
      exact handed.memory
    · rw [advance_pure_eq_continuation,law,PMF.support_map]
      exact ⟨c,by simp,rfl⟩
  have sample : SampleLoaded z f.natDegree (samplePolynomial g c) :=
    ⟨fun j hj => info.sample j (by omega),sample_natDegree_lt mf pos hb c,
      (show sampleBase W+f.natDegree ≤ sampleBase W+W by omega).trans (info.sampleInSpace rpos)⟩
  exact ⟨⟨info.pc,info.live,regs,info.stored,keepPool,gap,
    (frameNat _ (by decide) (by decide)).trans handed.width,
    (highNat _ (by decide)).trans handed.parity,memory,space⟩,
    (highNat _ (by decide)).trans lim,sample,by rw [info.cost,ops]⟩

end ANTLocal.Ch20.Berlekamp.B2Machine
end
