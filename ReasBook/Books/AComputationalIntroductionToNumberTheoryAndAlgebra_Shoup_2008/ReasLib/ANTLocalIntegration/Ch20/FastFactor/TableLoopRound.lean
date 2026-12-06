/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableLoopLayout
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic

/-! Reenter the same physical control block after removing a distinct-degree
factor and recording it in the compact output stream. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open EdFComplexity Polynomial ANTLocal.Computation.FieldRAM DdfMachine DistinctDegree EDFMachine
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open ANTLocal.Ch20.FrobeniusTestMachine

private theorem physical_step_data {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} {D : DdfState F} (v : SweepLaw f D) :
    let h := gcd D.f (X^(Fintype.card F^(D.k+1))-X)
    let y := ddfStep (Fintype.card F) D
    y.f=D.f /ₘ h ∧ y.L=D.L++(if h=1 then [] else [(h,D.k+1)]) ∧ y.k=D.k+1 := by
  let q := Fintype.card F
  have h : AdjoinRoot.mk D.f (advancePower q D.f D.h)=AdjoinRoot.mk D.f (X^(q^(D.k+1))) := by
    calc
      _ = AdjoinRoot.mk D.f (D.h^q) := AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
      _ = _ := by rw [map_pow,v.power_law,←map_pow,←pow_mul,pow_succ]
  have eq : gcd D.f (advancePower q D.f D.h-X)=gcd D.f (X^(q^(D.k+1))-X) :=
    gcd_eq_of_dvd_sub_right (by simpa only [sub_sub_sub_cancel_right] using AdjoinRoot.mk_eq_mk.mp h)
  obtain ⟨vf,vl,_,vk⟩ := sweep_step_data v
  dsimp only
  rw [← eq]
  exact ⟨vf,vl,vk⟩

attribute [local irreducible] run

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2200 in
theorem table_round_run {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : ANTLocal.Computation.FieldRAM.Program) (x : Input F) (t e finish : ℕ) (f : F[X])
    (fn : f ≠ 0) (w : TableLayout) (N : w.degree=f.natDegree) (D : DdfState F)
    (G H : ℕ → F[X]) (v : SweepLaw f D) (guard : sweepGuard D)
    (giants : ∀ j, 0 < j → j < w.m → f ∣ G j-X^(Fintype.card F^(j*w.m)))
    (babies : ∀ i, i < w.m → f ∣ H i-X^(Fintype.card F^i))
    (diff : ∀ j i, 0 < j → j < w.m → i < w.m → width (G j-H i) ≤ w.n)
    (site : ∀ u < 195, P[e+u]?=(tableRoundCode e finish)[u]?) (atHead : TableReady (run P x t) e w D G H) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             TableReady z e w (ddfStep (Fintype.card F) D) G H ∧
             z.fieldOps ≤ s.fieldOps+(2*w.n+4)*(2*w.n)+3*w.n+1+2*w.n*w.n ∧
             z.fieldSpace ≤ max s.fieldSpace w.cap := by
  obtain ⟨gSite,tail⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (tableRoundCode e finish).length,_ from site)
  obtain ⟨pSite,tail⟩ := table_placed_parts tail
  obtain ⟨sSite,tail⟩ := table_placed_parts tail
  obtain ⟨aSite,tail⟩ := table_placed_parts tail
  obtain ⟨rSite,backSite⟩ := table_placed_parts tail
  let S := run P x t
  let Y := ddfStep (Fintype.card F) D
  let h := gcd D.f (X^(Fintype.card F^(D.k+1))-X)
  have nt : w.n=w.degree+1 := rfl
  have DD := v.residual_degree_le fn
  have small : D.f.natDegree < w.n := by omega
  have it : D.k+1 ≤ (w.m-1)*w.m := by have ww:=w.covers; change 2*(D.k+1) ≤ D.f.natDegree at guard;omega
  obtain ⟨jp,jm,im,_⟩ := sweep_indices w.blockPositive (Nat.succ_pos _) it
  obtain ⟨nextF,nextL,nextK⟩ := physical_step_data v
  change Y.f=D.f /ₘ h at nextF;change Y.L=D.L++(if h=1 then [] else [(h,D.k+1)]) at nextL
  change Y.k=D.k+1 at nextK
  have hdiv : h ∣ D.f := gcd_dvd_left _ _
  have hne : h ≠ 0 := fun z => v.monic.ne_zero (zero_dvd_iff.mp (z ▸ hdiv))
  have hMon : h.Monic := (normalize_eq_self_iff_monic hne).mp (normalize_gcd _ _)
  have dh := natDegree_le_of_dvd hdiv v.monic.ne_zero
  have df : Y.f.natDegree=D.f.natDegree-h.natDegree := by rw [nextF,natDegree_divByMonic _ hMon]
  have hwidth : width D.f=D.f.natDegree+1 := by simp [width,v.monic.ne_zero]
  have hbound : h.natDegree < w.n := by omega
  let src := atHead.regs
  obtain ⟨p0,l0,tag,gf,go,gs,gr⟩ := table_guard_run P x t e finish D.f.natDegree D.k gSite
    atHead.pc atHead.live src.residual src.index src.one
  change 2*(D.k+1) ≤ D.f.natDegree at guard
  rw [if_pos guard] at p0
  have runPre := table_controls_run P x tablePrepare (t+3) (e+3) pSite p0 l0
  change run P x (t+9)=_ at runPre
  let mid := run P x (t+9)
  have baseReg (i : ℕ) (a : i ≠ 0) (b : i ≠ 1) (c : i ≠ 67) (d : i ≠ 68) (j : i ≠ 69) (g : i ≠ 78) (x79 : i ≠ 79) (x80 : i ≠ 80) :
      mid.naturals i=S.naturals i := by
    dsimp [mid,S];rw [runPre];simp [controlState,tablePrepare,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,a,b,c,d,j,g,gr i x79 x80]
  have midFields : mid.fields=S.fields := by dsimp [mid]; rw [runPre];exact gf
  have preHp : mid.pc=e+9 ∧ mid.status=.running ∧ mid.naturals 0=w.n ∧ mid.naturals 1=width D.f ∧
      mid.naturals 67=w.U+w.n ∧ mid.naturals 68=w.A ∧ mid.naturals 69=w.B ∧ mid.naturals 78=w.m ∧ mid.naturals 79=D.k+1 := by
    dsimp only [mid];rw [runPre];simp [controlState,tablePrepare,NatCommand.apply,NatCommand.effect,p0,l0,tag,
      gr 82 (by decide) (by decide),gr 83 (by decide) (by decide),gr 62 (by decide) (by decide),
      gr 66 (by decide) (by decide),gr 64 (by decide) (by decide),gr 72 (by decide) (by decide),
      gr 61 (by decide) (by decide),gr 63 (by decide) (by decide),src.zero,src.one,src.giant,src.baby,
      src.source,src.block,src.row,src.residual,hwidth]
  obtain ⟨mp,ml,m0,m1,m67,m68,m69,m78,m79⟩ := preHp
  obtain ⟨tt,p1,l1,low,quo,_,f1,o1,s1,r8,r1⟩ := table_step_run P x (t+9) (e+9) (e+107)
    w.m (D.k+1) w.n w.A w.B w.U f D.f G H w.blockPositive (Nat.succ_pos _) it v.monic v.residual_dvd v.squarefree
    giants babies (diff _ _ jp jm im) (by omega) le_rfl sSite mp ml m79 m78
    ((baseReg 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans src.row)
    m68 m69 ((baseReg 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans src.source)
    m67 m0 m1 (fun j hj jm i hi => (congrFun midFields _).trans (atHead.banks.giant j hj jm i hi))
    (fun j hj i hi => (congrFun midFields _).trans (atHead.banks.baby j hj i hi))
    (fun i hi => (congrFun midFields _).trans (atHead.banks.second i (by omega)))
    (fun i hi => (congrFun midFields _).trans (atHead.banks.source i hi))
  let t1 := t+9+tt
  have R1 (j : ℕ) (lo : 55 ≤ j) (j67 : j ≠ 67) (j68 : j ≠ 68) (j69 : j ≠ 69) (j71 : j ≠ 71) (j73 : j ≠ 73) (j74 : j ≠ 74)
      (j75 : j ≠ 75) (j76 : j ≠ 76) (j77 : j ≠ 77) (j78 : j ≠ 78) (j79 : j ≠ 79) (j80 : j ≠ 80) (j81 : j ≠ 81) :
      (run P x t1).naturals j=S.naturals j := (r1 _ lo j71 j73 j74 j75 j76 j77 j80 j81).trans
        (baseReg j (by omega) (by omega) j67 j68 j69 j78 j79 j80)
  have early : w.U+w.n < factorFieldBase w.degree := w.before_output
  have st1 := atHead.stored.transfer (z:=run P x t1)
    (fun j lo => by have base : 100 ≤ factorNatBase w.degree := by unfold factorNatBase;omega
                    apply R1 <;> omega)
    (fun j lo => (f1 j (by omega)).trans (congrFun midFields j))
  have keep79 := (r1 79 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans m79
  have safeReg i (safe : i=60 ∨ i=61 ∨ i=62 ∨ i=63 ∨ i=64 ∨ i=65 ∨ i=66 ∨ i=72 ∨ i=82 ∨ i=83) :=
    R1 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have regs1 := src.transfer safeReg
  obtain ⟨ta,pa,la,store2,fa,sa,ff,ra,rb⟩ := table_append_run P x t1 (e+107) w.degree (D.k+1) h D.L hMon
    (by omega) aSite p1 l1 regs1.degree regs1.zero regs1.one r8 keep79 st1 (fun j hi => low j (by omega))
  let t2 := t1+ta
  change TableStored (run P x t2) w.degree (D.L++(if h=1 then [] else [(h,D.k+1)])) at store2
  rw [←nextL] at store2
  have regs2 := regs1.transfer (z:=run P x t2) (fun i safe => by
    by_cases b : i ≤ 73
    · apply ra <;> omega
    · apply rb <;> omega)
  have deg2 := (ra 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r8
  have fit : Y.f.degree < (w.n-h.natDegree : ℕ) := by
    have yn : Y.f ≠ 0 := (sweep_step v).monic.ne_zero
    rw [degree_eq_natDegree yn,Nat.cast_lt,df];omega
  obtain ⟨ur,pr,lr,or',sr,data,rf,rr⟩ := table_reload_run P x t2 (e+141) w.n w.U h.natDegree Y.f
    hbound.le (by dsimp [TableLayout.U];omega) fit rSite pa la regs2.row regs2.source deg2
    (fun i hi => (ff _ (Or.inl (by omega))).trans ((quo i hi).trans (by rw [nextF])))
  let t3 := t2+ur
  have rKeep i (h62 : i ≠ 62) (h63 : i ≠ 63) (h67 : i ≠ 67) (h68 : i ≠ 68) (h69 : i ≠ 69)
      (h90 : i ≠ 90) (h91 : i ≠ 91) (h92 : i ≠ 92) (h93 : i ≠ 93) (h94 : i ≠ 94) :=
    rr i h62 h63 h67 h68 h69 h90 h91 h92 h93 h94
  obtain ⟨pend,lend,r61,r65,r62,r63,ef,eo,es,er⟩ := table_reenter_run P x t3 (e+190) e D.f.natDegree D.k h.natDegree
    backSite pr lr ((rKeep 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs2.residual)
    ((rKeep 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs2.index)
    ((rKeep 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans deg2)
  let t4 := t3+5
  have late i (safe : i=60 ∨ i=64 ∨ i=66 ∨ i=72 ∨ i=82 ∨ i=83 ∨ i=86 ∨ i=87 ∨ 100 ≤ i) :
      (run P x t4).naturals i=(run P x t2).naturals i :=
    (er i (by omega) (by omega) (by omega) (by omega)).trans
      (rKeep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have finalSt := store2.transfer (z:=run P x t4) (fun j hj => by apply late;unfold factorNatBase at hj;omega)
    (fun j hj => (congrFun ef j).trans (rf j (by omega)))
  have outputBound : (factorFields Y.L).length ≤ 2*w.degree := by
    have bd := (sweep_step v).buffer_bound.2
    change (factorFields Y.L).length ≤ _ at bd;omega
  have wr := w.table_start
  have high j (hj : w.A ≤ j) : (run P x t4).fields j=S.fields j :=
    (congrFun ef j).trans ((rf j (by omega)).trans ((ff j (Or.inr (by rw [←nextL];omega))).trans
      ((f1 j (by omega)).trans (congrFun midFields j))))
  have newRegs : TableRegs (run P x t4) w Y.f.natDegree Y.k :=
    ⟨(late 60 (by decide)).trans regs2.degree,r61.trans df.symm,r62,r63,(late 64 (by decide)).trans regs2.block,
    r65.trans nextK.symm,(late 66 (by decide)).trans regs2.source,(late 72 (by decide)).trans regs2.row,
    (late 82 (by decide)).trans regs2.giant,(late 83 (by decide)).trans regs2.baby⟩
  have newBanks : TableBanks (run P x t4) w Y.f G H :=
    ⟨fun i hi => (congrFun ef i).trans (data i hi).1,fun i hi => (congrFun ef _).trans (data i hi).2.1,
      fun i hi => (congrFun ef _).trans (data i hi).2.2,
      fun j hj jm i hi => (high _ (by omega)).trans (atHead.banks.giant j hj jm i hi),
      fun j hj i hi => (high _ (by omega)).trans (atHead.banks.baby j hj i hi)⟩
  have delta : t+(t4-t)=t4 := by dsimp [t4,t3,t2,t1];omega
  refine ⟨t4-t,?_⟩;dsimp only;rw [delta]
  refine ⟨⟨pend,lend,newRegs,newBanks,finalSt⟩,?_,?_⟩
  · have o0 : mid.fieldOps=S.fieldOps := by dsimp only [mid];rw [runPre];exact go
    change (run P x t1).fieldOps ≤ mid.fieldOps+(2*w.n+4)*(2*w.n)+3*w.n+1+2*w.n*w.n at o1
    rw [o0] at o1
    rw [eo,or',fa];exact o1
  · have s0 : mid.fieldSpace=S.fieldSpace := by dsimp only [mid];rw [runPre];exact gs
    change giantIndex w.m (D.k+1) < w.m at jm
    change 0 < giantIndex w.m (D.k+1) at jp
    change babyIndex w.m (D.k+1) < w.m at im
    change (run P x t1).fieldSpace ≤ max (max (max mid.fieldSpace (max (w.A+(giantIndex w.m (D.k+1)-1)*w.n+w.n) (w.B+babyIndex w.m (D.k+1)*w.n+w.n))) (2*w.n+2)) (w.U+w.n+1) at s1
    rw [s0] at s1
    change (run P x t2).fieldSpace ≤ max (run P x t1).fieldSpace _ at sa
    change (run P x t3).fieldSpace ≤ max (run P x t2).fieldSpace (w.U+w.n) at sr
    change (run P x t4).fieldSpace=(run P x t3).fieldSpace at es
    change (run P x t4).fieldSpace ≤ max S.fieldSpace w.cap
    rw [es]
    have big : w.B+w.m*w.n=w.cap := rfl
    have gb : (giantIndex w.m (D.k+1)-1)*w.n+w.n ≤ (w.m-1)*w.n := by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ (by omega)
    have bb : babyIndex w.m (D.k+1)*w.n+w.n ≤ w.m*w.n := by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ (by omega)
    have offset : w.B=w.A+(w.m-1)*w.n := rfl
    have u : w.U=2*w.n+2 := rfl
    rw [←nextL] at sa
    omega

end ANTLocal.Ch20.FastFactor
