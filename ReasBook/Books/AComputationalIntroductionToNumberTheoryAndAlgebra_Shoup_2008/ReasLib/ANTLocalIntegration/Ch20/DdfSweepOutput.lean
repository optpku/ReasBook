/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfSweepWindows
@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open Polynomial ANTLocal.Computation FieldRAM FrobeniusMachine DdfMachine EdFComplexity
attribute [local irreducible] run

theorem sweep_output {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (irr : Irreducible D.f) :
    let q:=Fintype.card F
    let d:=D.f.natDegree
    let input:=polynomialInput [q] [D.f]
    let t:=(if d=1 then 18 else 13)+1+d*sweepRoundFuel d q
    ∃ out space, factorizationOutput out (ddfFactorList q D) ∧
      Executes fullIrreducibleTape input out (t+5) ((if d=1 then 1 else 0)+d*(Nat.size q*(8*d*d))) space := by
  classical
  let q:=Fintype.card F
  let d:=D.f.natDegree
  let input:=polynomialInput [q] [D.f]
  let t:=(if d=1 then 18 else 13)+1+d*sweepRoundFuel d q
  obtain ⟨frame,cost⟩:=sweep_all_rounds D irr d (by rfl)
  let s:=run fullIrreducibleTape input t
  have pc : s.pc=209 := by simpa only [if_neg (show ¬d<D.f.natDegree from Nat.lt_irrefl _)] using frame.pc
  have alive : s.status=.running := frame.live
  have dreg : s.naturals 65=d := frame.degree
  have one : s.naturals 63=1 := frame.one
  have zero : s.naturals 62=0 := frame.zero
  have g0 : fullIrreducibleTape[209]?=some (.natConst 0 2) := rfl
  have g1 : fullIrreducibleTape[210]?=some (.natAdd 1 65 63) := rfl
  have g2 : fullIrreducibleTape[211]?=some (.natAdd 2 65 63) := rfl
  have g3 : fullIrreducibleTape[212]?=some (.natAdd 3 65 62) := rfl
  have g4 : fullIrreducibleTape[213]?=some .halt := rfl
  let z : State F := {s with
    pc := 213
    status := .done
    naturals:=Function.update (Function.update (Function.update (Function.update s.naturals 0 2) 1 (d+1)) 2 (d+1)) 3 d,
    fieldSpace:=max s.fieldSpace (d+1)}
  have result : run fullIrreducibleTape input (t+5)=z := by
    rw [show run fullIrreducibleTape input (t+5)=step fullIrreducibleTape (step fullIrreducibleTape (step fullIrreducibleTape (step fullIrreducibleTape (step fullIrreducibleTape s)))) from by simp only [run,s]]
    simp [step,pc,alive,g0,g1,g2,g3,g4,nextNat,dreg,one,zero,z]
  refine ⟨readOutput z,z.fieldSpace,?_,?_⟩
  · rw [irreducible_factor_list D irr]
    constructor
    · change (readOutput z).naturals=[d+1,d]
      simp [readOutput,z,List.ofFn_succ]
    · simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      change (readOutput z).fields=polynomialCoefficients D.f
      unfold readOutput
      simp only [z,Function.update_self,Function.update_of_ne (by decide : (1:ℕ)≠3),Function.update_of_ne (by decide : (1:ℕ)≠2)]
      unfold polynomialCoefficients
      congr 1
      funext i
      exact frame.modulus i.val i.isLt
  · change (run fullIrreducibleTape input (t+5)).status=.done ∧ _
    rw [result]
    exact ⟨rfl,rfl,cost,rfl⟩

/-- The full irreducible Frobenius sweep realizes the textbook dense-square
schedule and its cubic lower bound on one fixed tape. -/
theorem sweep_trace_lower :
    ∃ (code : Program) (C : ℕ), 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F[X]]
        (D : DdfLoop F), Irreducible D.f →
        let q:=Fintype.card F
        let d:=D.f.natDegree
        let input:=polynomialInput [q] [D.f]
        let squares:=(List.range d).flatMap (fun j => modularPowerSquareInputs D.f (ddfRun q D j).h q)
        ddfLoopLength q D=d ∧ (∀ j<d,(ddfRun q D j).f=D.f) ∧
        squares.length=d*(Nat.size q-1) ∧
        ∃ (out : Output F) (fuel ops space : ℕ), factorizationOutput out (ddfFactorList q D) ∧
          Executes code input out fuel ops space ∧ DenseSquareInstructions code input d fuel squares ∧
          d^3*(Nat.size q-1)≤ops ∧ ops≤C*d^3*Nat.size q := by
  classical
  refine ⟨fullIrreducibleTape,9,by decide,?_⟩
  intro F field finite dec
  letI : DecidableEq F := Classical.decEq F
  have eqdec : dec = (by clear dec; infer_instance : DecidableEq F[X]) := Subsingleton.elim _ _
  cases eqdec
  intro D irr
  let q:=Fintype.card F
  let d:=D.f.natDegree
  let t0:=(if d=1 then 18 else 13)+1
  let t:=t0+d*sweepRoundFuel d q
  let ops:=(if d=1 then 1 else 0)+d*(Nat.size q*(8*d*d))
  obtain ⟨len,same,count⟩:=irreducible_sweep_shape D irr
  obtain ⟨out,space,good,exec⟩:=sweep_output D irr
  obtain ⟨stamp,windows,_,ends,sep⟩:=sweep_windows D irr d (by rfl)
  refine ⟨len,same,count,out,t+5,ops,space,good,exec,?_,?_,?_⟩
  · exact dense_square_windows _ _ d _ _ stamp (fun k => Classical.choice (windows k))
      (fun k => (ends k).trans (Nat.le_add_right t 5)) sep
  · change d^3*(Nat.size q-1)≤ops
    have scale : d^3*(Nat.size q-1)≤d^3*Nat.size q:=Nat.mul_le_mul_left _ (Nat.sub_le ..)
    have eq : d*(Nat.size q*(8*d*d))=8*(d^3*Nat.size q) := by ring
    dsimp only [ops]
    rw [eq]
    omega
  · change ops≤9*d^3*Nat.size q
    have pos : 0<d^3*Nat.size q := Nat.mul_pos (pow_pos D.degree_pos _) (Nat.size_pos.mpr Fintype.card_pos)
    have eq : d*(Nat.size q*(8*d*d))=8*(d^3*Nat.size q) := by ring
    have bound : (if d=1 then 1 else 0)≤1 := by split_ifs <;> omega
    dsimp only [ops]
    rw [eq,show 9*d^3*Nat.size q=9*(d^3*Nat.size q) by ring]
    omega

end ANTLocal.Ch20.DdfFullSweepLower
