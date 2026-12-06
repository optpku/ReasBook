/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SplitDispatch
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Selection
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Det

@[expose] public section
namespace ANTLocal.Ch20.B2Machine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine (ddf_fetch)
open ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.Berlekamp (splitter)
open ANTLocal.Ch20.DistinctDegree (normalizePackedFuel)
open ANTLocal.Ch20.DistinctDegree.Quotient (quotientFuel)
open ANTLocal.Computation

def blockTrialCode (entry ret : ℕ) : Program :=
  blockReductionCode entry ++ splitTestCode (entry+47) (entry+301) ++
    ANTLocal.Ch20.EDFMachine.traceGcdCode (entry+301) ++
    ANTLocal.Ch20.EDFMachine.traceDivideCode (entry+394) ret

theorem blockTrialCode_length (entry ret : ℕ) : (blockTrialCode entry ret).length = 434 := by
  simp [blockTrialCode,blockReductionCode_length,splitTestCode_length,
    ANTLocal.Ch20.EDFMachine.traceGcdCode_length,ANTLocal.Ch20.EDFMachine.traceDivideCode_length]

structure BlockResult {F : Type*} [Field F] (s z : State F) (ret D e q : ℕ) (g a : F[X]) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  leftMono : a.Monic
  rightMono : (g/a).Monic
  product : a*(g/a)=g
  leftDegree : z.naturals 8=a.natDegree
  rightDegree : (g/a).natDegree=e-a.natDegree
  leftCoefficients : ∀ i < e+1, z.fields i=a.coeff i
  rightCoefficients : ∀ i < e+1-a.natDegree, z.fields (10*e+2+(a.natDegree+i))=(g/a).coeff i
  charge : z.fieldOps ≤ s.fieldOps+2*D*e+64*e^2*Nat.size q
  space : z.fieldSpace ≤ max s.fieldSpace (32*(D+1))
  nats : ∀ r, 132 ≤ r → z.naturals r=s.naturals r
  frame : ∀ x, 32*(D+1) ≤ x → z.fields x=s.fields x

theorem log_eq_size_sub_one {q : ℕ} (p : 0 < q) : Nat.log 2 q=Nat.size q-1 := by
  have pos := Nat.size_pos.mpr p
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · apply Nat.lt_size.mp
    omega
  · rw [Nat.sub_add_cancel (show 1 ≤ Nat.size q by omega)]
    exact Nat.lt_size_self _

/-- Reducing the input and the composed test does not alter its monic GCD. -/
theorem reduced_test_monicGCD {F : Type*} [Field F] [DecidableEq F] (g v poly : F[X])
    (gm : g.Monic) :
    monicGCD ((poly.comp (v%ₘg))%ₘg) g=monicGCD (poly.comp v) g := by
  let a := (poly.comp (v%ₘg))%ₘg
  let b := poly.comp v
  have eq : AdjoinRoot.mk g a=AdjoinRoot.mk g b := by
    have mr (u : F[X]) : AdjoinRoot.mk g (u%ₘg)=AdjoinRoot.mk g u :=
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
    change AdjoinRoot.mk g ((poly.comp (v%ₘg))%ₘg)=AdjoinRoot.mk g (poly.comp v)
    rw [mr,←AdjoinRoot.aeval_eq,←AdjoinRoot.aeval_eq,Polynomial.aeval_comp,
      Polynomial.aeval_comp,AdjoinRoot.aeval_eq,AdjoinRoot.aeval_eq,mr]
  have congru : g ∣ a-b := AdjoinRoot.mk_eq_mk.mp eq
  obtain ⟨ma,ha⟩ := ANTLocal.Ch20.EqualDegreeOutput.monicGCD_spec a g gm
  obtain ⟨mb,hb⟩ := ANTLocal.Ch20.EqualDegreeOutput.monicGCD_spec b g gm
  have agree (d : F[X]) (hd : d ∣ g) : d ∣ a ↔ d ∣ b := dvd_iff_dvd_of_dvd_sub (hd.trans congru)
  have ad : monicGCD a g ∣ a ∧ monicGCD a g ∣ g := (ha _).mp dvd_rfl
  have bd : monicGCD b g ∣ b ∧ monicGCD b g ∣ g := (hb _).mp dvd_rfl
  exact eq_of_monic_of_associated ma mb (associated_of_dvd_dvd
    ((hb _).2 ⟨(agree _ ad.2).1 ad.1,ad.2⟩)
    ((ha _).2 ⟨(agree _ bd.2).2 bd.1,bd.2⟩))

attribute [local irreducible] run

set_option maxHeartbeats 2500000 in
theorem blockTrial_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (t entry ret D e : ℕ) (g v : F[X])
    (fetch : ∀ j < 434, code[entry+j]?=(blockTrialCode entry ret)[j]?)
    (init : BlockInput (run code input t) entry D e (Fintype.card F) g v)
    (ep : 0 < e) (le : e ≤ D) (gm : g.Monic) (gd : g.natDegree=e) (vd : v.degree < (D : ℕ)) :
    let q := Fintype.card F
    let a := monicGCD ((splitter F).comp v) g
    ∃ fuel, BlockResult (run code input t) (run code input (t+fuel)) ret D e q g a := by
  let q := Fintype.card F
  let s := run code input t
  let p := blockReductionCode entry
  let x := splitTestCode (entry+47) (entry+301)
  let y := ANTLocal.Ch20.EDFMachine.traceGcdCode (entry+301)
  let z := ANTLocal.Ch20.EDFMachine.traceDivideCode (entry+394) ret
  have all : ∀ j < (p++x++y++z).length, code[entry+j]?=(p++x++y++z)[j]? := by
    change ∀ j < (blockTrialCode entry ret).length, _
    rwa [blockTrialCode_length]
  have lp : p.length=47 := blockReductionCode_length _
  have lx : x.length=254 := splitTestCode_length _ _
  have ly : y.length=93 := ANTLocal.Ch20.EDFMachine.traceGcdCode_length _
  have lz : z.length=40 := ANTLocal.Ch20.EDFMachine.traceDivideCode_length _ _
  have fp : ∀ j < 47, code[entry+j]?=p[j]? := by
    simpa only [List.nil_append,List.length_nil,Nat.add_zero,List.append_assoc,lp] using
      (ddf_fetch code [] p (x++y++z) entry (by simpa only [List.nil_append,List.append_assoc] using all))
  have fx : ∀ j < 254, code[entry+47+j]?=x[j]? := by
    simpa only [lp,lx] using (ddf_fetch code p x (y++z) entry (by simpa only [List.append_assoc] using all))
  have fy : ∀ j < 93, code[entry+301+j]?=y[j]? := by
    simpa only [List.length_append,lp,lx,ly,Nat.reduceAdd] using
      ddf_fetch code (p++x) y z entry all
  have fz : ∀ j < 40, code[entry+394+j]?=z[j]? := by
    simpa only [List.length_append,lp,lx,ly,lz,List.append_nil,Nat.reduceAdd] using
      ddf_fetch code (p++x++y) z [] entry (by simpa only [List.append_nil] using all)
  let beta := v%ₘg
  let test := ((splitter F).comp beta)%ₘg
  let a := monicGCD test g
  have g1 : g ≠ 1 := by intro e'; rw [e',natDegree_one] at gd; omega
  have bd : beta.natDegree < e := gd ▸ natDegree_modByMonic_lt _ gm g1
  have td : test.natDegree < e := gd ▸ natDegree_modByMonic_lt _ gm g1
  let t₁ := t+blockReductionFuel D e
  let t₂ := t₁+splitTestFuel e q
  let s₁ := run code input t₁
  let s₂ := run code input t₂
  have reduced : ReductionResult s s₁ entry D e g v :=
    blockReduction_correct code input t entry D e q g v fp init ep le gm gd vd
  have start : SplitTestStart s₁ (entry+47) e q g beta :=
    ⟨reduced.pc,reduced.live,reduced.degreeReg,(reduced.naturals _ (by decide)).trans init.card,
      (reduced.naturals _ (by decide)).trans (init.log.trans (log_eq_size_sub_one Fintype.card_pos)),
      (reduced.naturals _ (by decide)).trans init.parity,
      reduced.modulus,reduced.residue,reduced.zero⟩
  have tested : SplitTestResult s₁ s₂ (entry+301) e q g test :=
    splitTest_correct code input t₁ (entry+47) (entry+301) e g beta ep gm gd bd fx start
  obtain ⟨gcdFuel,gcd⟩ := ANTLocal.Ch20.EDFMachine.traceGcd_correct code input t₂ (entry+301) e g test
    fy tested.pc tested.live tested.ports tested.modulus tested.result gm gd ep td
  let t₃ := t₂+gcdFuel
  let s₃ := run code input t₃
  have newPorts : ANTLocal.Ch20.EDFMachine.TracePorts s₃ e := tested.ports.congr (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    exact gcd.nats _ (by omega))
  let divFuel := normalizePackedFuel (a.natDegree+1)+13+quotientFuel a.natDegree (e+1)
  let t₄ := t₃+divFuel
  let s₄ := run code input t₄
  have divided : ANTLocal.Ch20.EDFMachine.TraceDivideResult s₃ s₄ ret e g a :=
    ANTLocal.Ch20.EDFMachine.traceDivide_correct code input t₃ (entry+394) ret e g test fz
      (gcd.pc.trans (by omega)) gcd.live newPorts gcd.gcdWidth gcd.gcdCoefficients gcd.gcdFits gcd.saved gm gd
  have ad : a.natDegree ≤ e := by
    have div : a ∣ g := ⟨g/a,divided.product.symm⟩
    exact (natDegree_le_of_dvd div gm.ne_zero).trans_eq gd
  have fixedCost : ANTLocal.Ch20.IPTCost.denseGcdCount (e+1)+(a.natDegree+1)+
      2*a.natDegree*(e+1-a.natDegree) ≤ 55*e^2 := by
    have eSq : e ≤ e^2 := by
      simpa [pow_two] using Nat.mul_le_mul_left e (show 1 ≤ e by omega)
    have oneSq : 1 ≤ e^2 := (show 1 ≤ e by omega).trans eSq
    have mul : 2*a.natDegree*(e+1-a.natDegree) ≤ 2*e*(e+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 ad) (Nat.sub_le _ _)
    unfold ANTLocal.Ch20.IPTCost.denseGcdCount
    nlinarith only [eSq,oneSq,ad,mul]
  have final : BlockResult s s₄ ret D e q g a := by
    refine ⟨divided.pc,divided.live,divided.leftMono,divided.rightMono,divided.product,
      divided.leftDegree,divided.rightDegree,divided.leftCoefficients,divided.rightCoefficients,
      ?_,?_,?_,?_⟩
    · rw [divided.charge]
      have c₁ := reduced.ops
      have c₂ := tested.charge
      have c₃ : s₃.fieldOps ≤ s₂.fieldOps+ANTLocal.Ch20.IPTCost.denseGcdCount (e+1) := gcd.charge
      have first : 2*e*(D-e) ≤ 2*D*e := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          Nat.mul_le_mul_left (2*e) (Nat.sub_le D e)
      have sz : 1 ≤ Nat.size q := Nat.size_pos.mpr Fintype.card_pos
      have m := Nat.mul_le_mul_left (55*e^2) sz
      rw [Nat.mul_one] at m
      have merged : 9*e^2*Nat.size q+55*e^2*Nat.size q=64*e^2*Nat.size q := by ring
      change s₃.fieldOps+(a.natDegree+1)+2*a.natDegree*(e+1-a.natDegree)≤_
      omega
    · have low (u : ℕ) (hu : u ≤ 32*(D+1)) : u ≤ max s.fieldSpace (32*(D+1)) :=
        hu.trans (le_max_right _ _)
      have xroom := tested.space.trans (max_le reduced.space (low _ (by omega)))
      have yroom := gcd.space.trans (max_le xroom (low _ (by omega)))
      exact divided.space.trans (max_le yroom (low _ (by omega)))
    · intro j hj
      exact (divided.nats _ (by omega) (by omega)).trans
        ((gcd.nats _ (by omega)).trans ((tested.nats _ hj).trans (reduced.naturals _ hj)))
    · intro j hj
      exact (divided.frame _ (by omega)).trans
        ((gcd.frame _ (by omega)).trans ((tested.frame _ (by omega)).trans (reduced.frame _ hj)))
  have same : a=monicGCD ((splitter F).comp v) g := reduced_test_monicGCD g v (splitter F) gm
  refine ⟨blockReductionFuel D e+splitTestFuel e q+gcdFuel+divFuel,?_⟩
  have eq : t+(blockReductionFuel D e+splitTestFuel e q+gcdFuel+divFuel)=t₄ := by
    dsimp [t₄,t₃,t₂,t₁]; omega
  change BlockResult s (run code input (t+(blockReductionFuel D e+splitTestFuel e q+gcdFuel+divFuel))) ret D e q g _
  rw [eq,←same]
  exact final

open ANTLocal.Ch20.EDFMachine (Placed deterministic PositiveTape FiniteMemory shadowTape shadowInput
  shadow_seed shadowTape_fetch advance_of_shadow withPriorCharge)

set_option maxHeartbeats 2400000 in
theorem blockTrial_afterSample {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : RandomFieldRAM.Program) (s : State F) (draws entry ret D e : ℕ) (g v : F[X])
    (safe : PositiveTape (RandomFieldRAM.deterministicCode code))
    (entryPos : 0 < entry)
    (loc : Placed code entry (deterministic (blockTrialCode entry ret)))
    (memory : FiniteMemory s)
    (init : BlockInput s entry D e (Fintype.card F) g v)
    (ep : 0 < e) (le : e ≤ D) (gm : g.Monic) (gd : g.natDegree=e) (vd : v.degree < (D : ℕ)) :
    let q := Fintype.card F
    let a := monicGCD ((splitter F).comp v) g
    ∃ fuel z, advance code fuel (PMF.pure (s,draws))=PMF.pure (z,draws) ∧
      BlockResult s z ret D e q g a := by
  let detTape := RandomFieldRAM.deterministicCode code
  let tape := shadowTape detTape s.pc
  obtain ⟨N,natZero⟩ := memory.naturals
  let inp := shadowInput s N
  have seed : run tape inp 1={s with fieldOps:=0} :=
    shadow_seed detTape s N init.live natZero memory.fields
  have rf : ∀ j < 434, tape[entry+j]?=(blockTrialCode entry ret)[j]? := by
    intro j hj
    have positive : 0 < entry+j := by omega
    rw [show tape[entry+j]?=detTape[entry+j]? from shadowTape_fetch detTape s.pc _ positive]
    have found := loc j (by rwa [deterministic,List.length_map,blockTrialCode_length])
    simp only [detTape,RandomFieldRAM.deterministicCode,List.getElem?_map,found,
      deterministic,List.getElem?_map,Option.map_map]
    cases (blockTrialCode entry ret)[j]? <;> rfl
  have seeded : BlockInput (run tape inp 1) entry D e (Fintype.card F) g v := by
    rw [seed]
    exact ⟨init.pc,init.live,init.degreeReg,init.sampleBase,init.sampleWidth,init.card,
      init.log,init.parity,init.modulus,init.sample,init.sampleExtent,init.zero⟩
  obtain ⟨fuel,out⟩ := blockTrial_correct tape inp 1 entry ret D e g v rf seeded ep le gm gd vd
  let z := run tape inp (1+fuel)
  have p : 0 < s.pc := init.pc.symm ▸ entryPos
  have eq := advance_of_shadow code s N draws fuel safe p init.live natZero memory.fields out.live
  refine ⟨fuel,withPriorCharge s.fieldOps z,eq,?_⟩
  refine ⟨out.pc,out.live,out.leftMono,out.rightMono,out.product,out.leftDegree,out.rightDegree,
    out.leftCoefficients,out.rightCoefficients,?_,?_,?_,?_⟩
  · have bound := out.charge
    rw [seed] at bound
    change z.fieldOps ≤ 0+2*D*e+64*e^2*Nat.size (Fintype.card F) at bound
    change z.fieldOps+s.fieldOps ≤ s.fieldOps+2*D*e+64*e^2*Nat.size (Fintype.card F)
    omega
  · have bound := out.space
    rw [seed] at bound
    exact bound
  · intro r hr
    have h := out.nats r hr
    rw [seed] at h
    exact h
  · intro x hx
    have h := out.frame x hx
    rw [seed] at h
    exact h

end ANTLocal.Ch20.B2Machine
end
