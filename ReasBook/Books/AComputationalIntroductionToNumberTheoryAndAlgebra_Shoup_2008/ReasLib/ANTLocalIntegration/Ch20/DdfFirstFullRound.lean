/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfFullStart
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfFixedRound
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.DdfMachine EdFComplexity Polynomial

/-- The complete raw-input prefix needed before the first DDF gcd. -/
def firstRoundCode : Program := fullSweepStart ++ resetPowerCode 18 ++ modularPowerCode 49

/-- On the actual raw encoding the first sweep computes X^q mod f, charges
the linear-input fix exactly once, and witnesses every requested dense
square on the same run. An ambient tape may continue into a gcd at pc 196. -/
theorem first_round_from_raw {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (p : Irreducible D.f) (tail : Program) :
    let code:=firstRoundCode++tail
    let q:=Fintype.card F
    let d:=D.f.natDegree
    let h:=(X:F[X])%ₘD.f
    let input:=polynomialInput [q] [D.f]
    let init:=if d=1 then 18 else 13
    let fuel:=init+resetPowerFuel d q+Nat.size q*powerRoundFuel d+2
    let z:=run code input fuel
    z.pc=196 ∧ z.status=.running ∧ PowerBanks z d D.f h ((h^q)%ₘD.f) ∧
      z.fieldOps=(if d=1 then 1 else 0)+Nat.size q*(8*d*d) ∧
      DenseSquareInstructions code input d fuel (modularPowerSquareInputs D.f h q) := by
  let code:=firstRoundCode++tail
  let q:=Fintype.card F
  let d:=D.f.natDegree
  let input:=polynomialInput [q] [D.f]
  let init:=if d=1 then 18 else 13
  have startFetch (i : ℕ) (hi : i<18) : code[i]?=fullSweepStart[i]? := by
    have pre : fullSweepStart.length=18 := rfl
    change ((fullSweepStart++resetPowerCode 18++modularPowerCode 49)++tail)[i]?=_
    simp only [List.append_assoc]
    exact List.getElem?_append_left (pre ▸ hi)
  have resetFetch (i : ℕ) (hi : i<31) : code[18+i]?=(resetPowerCode 18)[i]? := by
    change ((fullSweepStart++resetPowerCode 18++modularPowerCode 49)++tail)[18+i]?=_
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (show fullSweepStart.length ≤ 18+i by change 18≤18+i;omega),
      show fullSweepStart.length=18 by rfl,Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa only [resetPowerCode_length] using hi)
  have body (i : ℕ) (hi : i<147) : code[18+31+i]?=(modularPowerCode (18+31))[i]? := by
    change (((fullSweepStart++resetPowerCode 18)++modularPowerCode 49)++tail)[49+i]?=_
    rw [List.append_assoc (fullSweepStart++resetPowerCode 18)]
    have len : (fullSweepStart++resetPowerCode 18).length=49 := rfl
    rw [List.getElem?_append_right (show (fullSweepStart++resetPowerCode 18).length≤49+i by rw [len];omega),
      len,Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa only [modularPowerCode_length] using hi)
  have ok:=full_sweep_start_correct code q D.f D.monic D.degree_pos startFetch
  obtain ⟨ep,live,banks,ops,trace,_⟩ := irreducible_power_round D p 0 D.degree_pos code input
    init 18 resetFetch body ok.pc ok.live ok.zero ok.one ok.card ok.width ok.modulus ok.base
  refine ⟨ep,live,banks,?_,trace⟩
  rw [ops,ok.ops]

end ANTLocal.Ch20.DdfFullSweepLower
