/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfSweepReturn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfFullStart
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine DdfMachine EdFComplexity

def sweepRoundFuel (d q : ℕ) := resetPowerFuel d q + Nat.size q*powerRoundFuel d+2+4+(6*d+1)+2

def fullIrreducibleTape : Program :=
  fullSweepStart ++ [Instr.natConst 90 0] ++ resetPowerCode 19 ++ modularPowerCode 50 ++
  returnCode 197 19 209 ++
  [.natConst 0 2, .natAdd 1 65 63, .natAdd 2 65 63, .natAdd 3 65 62, .halt]

structure SweepFrame {F : Type*} [Field F] [Fintype F] [DecidableEq F[X]]
    (D : DdfLoop F) (j : ℕ) (s : State F) : Prop where
  pc : s.pc=if j<D.f.natDegree then 19 else 209
  live : s.status=.running
  zero : s.naturals 62=0
  one : s.naturals 63=1
  card : s.naturals 64=Fintype.card F
  degree : s.naturals 65=D.f.natDegree
  index : s.naturals 90=j
  modulus : ∀ i<D.f.natDegree+1,s.fields i=D.f.coeff i
  base : j<D.f.natDegree → ∀ i<D.f.natDegree,
    s.fields (D.f.natDegree+1+i)=(ddfRun (Fintype.card F) D j).h.coeff i

private theorem fetch_reset (i : ℕ) (hi : i<31) :
    fullIrreducibleTape[19+i]?=(resetPowerCode 19)[i]? := by
  have len : (fullSweepStart++[Instr.natConst 90 0]).length=19 := rfl
  have f:=ddf_fetch fullIrreducibleTape (fullSweepStart++[Instr.natConst 90 0]) (resetPowerCode 19)
    (modularPowerCode 50++returnCode 197 19 209++[.natConst 0 2,.natAdd 1 65 63,.natAdd 2 65 63,.natAdd 3 65 62,.halt]) 0
    (fun k hk => by simp only [fullIrreducibleTape,List.append_assoc,Nat.zero_add]) i (by simpa only [resetPowerCode_length] using hi)
  simpa only [Nat.zero_add,len] using f

private theorem fetch_body (i : ℕ) (hi : i<147) :
    fullIrreducibleTape[50+i]?=(modularPowerCode 50)[i]? := by
  have len : (fullSweepStart++[Instr.natConst 90 0]++resetPowerCode 19).length=50 := rfl
  have f:=ddf_fetch fullIrreducibleTape (fullSweepStart++[Instr.natConst 90 0]++resetPowerCode 19) (modularPowerCode 50)
    (returnCode 197 19 209++[.natConst 0 2,.natAdd 1 65 63,.natAdd 2 65 63,.natAdd 3 65 62,.halt]) 0
    (fun k hk => by simp only [fullIrreducibleTape,List.append_assoc,Nat.zero_add]) i (by simpa only [modularPowerCode_length] using hi)
  simpa only [Nat.zero_add,len] using f

private theorem fetch_return (i : ℕ) (hi : i<12) :
    fullIrreducibleTape[197+i]?=(returnCode 197 19 209)[i]? := by
  change ((_++returnCode 197 19 209)++_)[197+i]?=_
  rw [List.append_assoc,List.getElem?_append_right (by change 197≤197+i;omega)]
  change ((returnCode 197 19 209)++_)[197+i-197]?=_
  rw [Nat.add_sub_cancel_left]
  exact List.getElem?_append_left (by change i<12;exact hi)

attribute [local irreducible] run

set_option maxHeartbeats 900000 in
/-- One completed Frobenius round transfers its actual remainder to the
next input bank and selects the back edge or the output segment. -/
theorem sweep_round_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (irr : Irreducible D.f) (input : Input F) (t j : ℕ)
    (hj : j<D.f.natDegree) (frame : SweepFrame D j (run fullIrreducibleTape input t)) :
    SweepFrame D (j+1) (run fullIrreducibleTape input (t+sweepRoundFuel D.f.natDegree (Fintype.card F))) ∧
    (run fullIrreducibleTape input (t+sweepRoundFuel D.f.natDegree (Fintype.card F))).fieldOps=
      (run fullIrreducibleTape input t).fieldOps+Nat.size (Fintype.card F)*(8*D.f.natDegree*D.f.natDegree) := by
  let q:=Fintype.card F
  let d:=D.f.natDegree
  let t1:=t+resetPowerFuel d q+Nat.size q*powerRoundFuel d+2
  have pc : (run fullIrreducibleTape input t).pc=19 := by simpa [hj] using frame.pc
  obtain ⟨ep,live,banks,ops,_,regs⟩ := irreducible_power_round D irr j hj fullIrreducibleTape input t 19
    fetch_reset fetch_body pc frame.live frame.zero frame.one frame.card frame.degree frame.modulus (frame.base hj)
  have keep := fun (i : ℕ) (hi : 60 ≤ i) (a : i ≠ 67) (b : i ≠ 68) (c : i ≠ 69) => regs i hi a b c
  have r62 := (keep 62 (by decide) (by decide) (by decide) (by decide)).trans frame.zero
  have r63 := (keep 63 (by decide) (by decide) (by decide) (by decide)).trans frame.one
  have r64 := (keep 64 (by decide) (by decide) (by decide) (by decide)).trans frame.card
  have r65 := (keep 65 (by decide) (by decide) (by decide) (by decide)).trans frame.degree
  have r90 := (keep 90 (by decide) (by decide) (by decide) (by decide)).trans frame.index
  obtain ⟨pc2,live2,zero,one,card,deg,idx,mod,base,cost⟩ :=
    return_correct fullIrreducibleTape input t1 197 19 209 d j q D.f
      (ddfRun q D j).h (((ddfRun q D j).h^q)%ₘD.f) fetch_return ep live r62 r63 r64 r65 r90 banks
  have tm : t1+4+(6*d+1)+2=t+sweepRoundFuel d q := by dsimp [t1,sweepRoundFuel];omega
  simp only [t1,sweepRoundFuel,Nat.add_assoc] at pc2 live2 zero one card deg idx mod base cost ops ⊢
  refine ⟨⟨pc2,live2,zero,one,card,deg,idx,mod,?_⟩,cost.trans ops⟩
  intro next i hi
  rw [irreducible_next_base D irr j next]
  simpa only [Nat.add_assoc] using base i hi

/-- Starting from the encoded source polynomial, the same fixed tape executes
all degree-many Frobenius rounds. Each return really supplies the next base. -/
theorem sweep_all_rounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (irr : Irreducible D.f) (j : ℕ) (hj : j≤D.f.natDegree) :
    let q:=Fintype.card F
    let d:=D.f.natDegree
    let input:=polynomialInput [q] [D.f]
    let t0:=(if d=1 then 18 else 13)+1
    let t:=t0+j*sweepRoundFuel d q
    SweepFrame D j (run fullIrreducibleTape input t) ∧
      (run fullIrreducibleTape input t).fieldOps=(if d=1 then 1 else 0)+j*(Nat.size q*(8*d*d)) := by
  let q:=Fintype.card F
  let d:=D.f.natDegree
  let input:=polynomialInput [q] [D.f]
  let t0:=(if d=1 then 18 else 13)+1
  induction j with
  | zero =>
    have fetch (k : ℕ) (hk : k<18) : fullIrreducibleTape[k]?=fullSweepStart[k]? := by
      unfold fullIrreducibleTape
      simp only [List.append_assoc]
      exact List.getElem?_append_left (by change k<18;exact hk)
    have h:=full_sweep_start_correct fullIrreducibleTape q D.f D.monic D.degree_pos fetch
    have get18 : fullIrreducibleTape[18]?=some (.natConst 90 0) := rfl
    have hpc : (run fullIrreducibleTape input (if d=1 then 18 else 13)).pc=18 := h.pc
    have hlive : (run fullIrreducibleTape input (if d=1 then 18 else 13)).status=.running := h.live
    have eq : run fullIrreducibleTape input t0 =
        nextNat (run fullIrreducibleTape input (if d=1 then 18 else 13)) 90 0 := by
      rw [show run fullIrreducibleTape input t0=step fullIrreducibleTape (run fullIrreducibleTape input (if d=1 then 18 else 13)) from by dsimp only [t0];rw [run]]
      simp [step,hpc,hlive,get18]
    dsimp only
    simp only [Nat.zero_mul,Nat.add_zero]
    rw [eq]
    refine ⟨⟨?_,h.live,?_,?_,?_,?_,?_,h.modulus,?_⟩,h.ops⟩
    · simpa [nextNat,D.degree_pos] using hpc
    · simpa [nextNat] using h.zero
    · simpa [nextNat] using h.one
    · simpa [nextNat] using h.card
    · simpa [nextNat] using h.width
    · simp [nextNat]
    · intro _ i hi
      exact h.base i hi
  | succ j ih =>
    obtain ⟨frame,cost⟩ := ih (by omega)
    obtain ⟨next,spent⟩ := sweep_round_correct D irr input (t0+j*sweepRoundFuel d q) j (by omega) frame
    have tm : t0+j*sweepRoundFuel d q+sweepRoundFuel d q=t0+(j+1)*sweepRoundFuel d q := by ring
    rw [tm] at next spent
    refine ⟨next,?_⟩
    rw [spent,cost,Nat.add_mul,Nat.one_mul]
    omega
end ANTLocal.Ch20.DdfFullSweepLower
