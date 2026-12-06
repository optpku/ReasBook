/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfPowerSchedule
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfFullSweepLower
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.DdfMachine
open ANTLocal.Ch20.DistinctDegree EdFComplexity Polynomial

/-- The original algebraic input to each irreducible sweep fits the register
bank, including the reduced value of X on linear moduli. -/
theorem irreducible_base_degree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (p : Irreducible D.f) (j : ℕ) (hj : j<D.f.natDegree) :
    (ddfRun (Fintype.card F) D j).h.natDegree<D.f.natDegree := by
  let q:=Fintype.card F
  cases j with
  | zero => exact sweep_init_reduced D
  | succ i =>
    let s:=ddfRun q D i
    have previous := irreducible_before_last D p i (by omega)
    have prev : s.f≠1 := fun eq => p.ne_one (previous.1.symm.trans eq)
    have next := irreducible_before_last D p (i+1) hj
    have go : ddfRun q D (i+1)=ddfStep q s := by
      unfold ddfRun
      rw [Function.iterate_succ_apply']
      change (if s.f=1 then s else ddfStep q s)=_
      rw [if_neg prev]
    have ne : (ddfStep q s).f≠1 := by
      rw [←go]
      exact fun eq => p.ne_one (next.1.symm.trans eq)
    have reduced:=sweep_step_reduced previous.2.2 ne
    rw [←go] at reduced
    exact next.1 ▸ reduced

/-- Before the final gcd removes the unique irreducible factor, the power
returned by the current call is exactly the base of the next DDF round. -/
theorem irreducible_next_base {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (p : Irreducible D.f) (j : ℕ) (hj : j+1<D.f.natDegree) :
    let q:=Fintype.card F
    (ddfRun q D (j+1)).h=((ddfRun q D j).h^q)%ₘD.f := by
  let q:=Fintype.card F
  let s:=ddfRun q D j
  have prev:=irreducible_before_last D p j (by omega)
  have different : s.f≠1 := fun eq => p.ne_one (prev.1.symm.trans eq)
  have go : ddfRun q D (j+1)=ddfStep q s := by
    unfold ddfRun
    rw [Function.iterate_succ_apply']
    change (if s.f=1 then s else ddfStep q s)=_
    rw [if_neg different]
  have next:=irreducible_before_last D p (j+1) hj
  obtain ⟨residual,_,base,_⟩ := sweep_step_data prev.2.2
  change (ddfRun q D (j+1)).h=_
  rw [go,base,←residual,←go,next.1]
  change (if _ then advancePower q s.f s.h else advancePower q s.f s.h %ₘ D.f)=_
  rw [show s.f = D.f from prev.1]
  have v : (s.h^q%ₘD.f)%ₘD.f=s.h^q%ₘD.f :=
    (modByMonic_eq_self_iff D.monic).2 (degree_modByMonic_lt _ D.monic)
  simp only [advancePower,v,ite_self]
  rfl

/-- A reset and full Frobenius powering call on the irreducible path, with
its binary schedule witnessed by actual instructions in the same run.
The field-operation counter advances by precisely eight dense products'
coefficient cost per digit. -/
theorem irreducible_power_round {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (p : Irreducible D.f) (round : ℕ) (hr : round<D.f.natDegree)
    (code : Program) (input : Input F) (t entry : ℕ)
    (reset : ∀ i<31,code[entry+i]?=(resetPowerCode entry)[i]?)
    (body : ∀ i<147,code[entry+31+i]?=(modularPowerCode (entry+31))[i]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (r62 : (run code input t).naturals 62=0) (r63 : (run code input t).naturals 63=1)
    (r64 : (run code input t).naturals 64=Fintype.card F)
    (r65 : (run code input t).naturals 65=D.f.natDegree)
    (modulus : ∀ i<D.f.natDegree+1,(run code input t).fields i=D.f.coeff i)
    (base : ∀ i<D.f.natDegree,(run code input t).fields (D.f.natDegree+1+i)=
      (ddfRun (Fintype.card F) D round).h.coeff i) :
    let q:=Fintype.card F
    let d:=D.f.natDegree
    let h:=(ddfRun q D round).h
    let finish:=t+resetPowerFuel d q+Nat.size q*powerRoundFuel d+2
    let z:=run code input finish
    z.pc=entry+178 ∧ z.status=.running ∧ PowerBanks z d D.f h ((h^q)%ₘD.f) ∧
      z.fieldOps=(run code input t).fieldOps+Nat.size q*(8*d*d) ∧
      DenseSquareInstructions code input d finish (modularPowerSquareInputs D.f h q) ∧
      (∀ (i : ℕ), (60 ≤ i) → (i ≠ 67) → (i ≠ 68) → (i ≠ 69) → z.naturals i = (run code input t).naturals i) := by
  let q:=Fintype.card F
  let d:=D.f.natDegree
  let h:=(ddfRun q D round).h
  let tm:=t+resetPowerFuel d q
  have pos : 0<q := Fintype.card_pos
  have ready:=resetPower_correct code input t entry d q D.f h D.degree_pos pos reset pc live
    r62 r63 r64 r65 modulus base
  have dh:=irreducible_base_degree D p round hr
  obtain ⟨ep,active,_,banks,ops,_,regs,_⟩ := modularPower_framed_correct code input tm (entry+31)
    d q D.f h body D.degree_pos D.monic rfl dh ready.pc ready.live ready.regs ready.banks
  have trace:=power_source_square_instructions code input tm (entry+31) d q D.f h body D.degree_pos
    pos D.monic rfl dh ready.pc ready.live ready.regs ready.banks
  refine ⟨ep,active,banks,?_,trace,?_⟩
  · rw [ops,ready.ops]
  · intro i hi a b c
    exact (regs i (by omega)).trans (ready.highRegs i hi a b c)

end ANTLocal.Ch20.DdfFullSweepLower
