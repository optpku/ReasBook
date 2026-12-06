/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.DdfHighLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.DdfPublicInput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeedStart
import Mathlib.Tactic

/-! Uniform deterministic field-RAM realization of fast distinct-degree factorization.
The sole cardinality-dependent field cost is the initial computation of X^q mod f. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial EdFComplexity ANTLocal.Computation EDFMachine
open Berlekamp.B2Machine

def ddfWithPrefix (startup : FieldRAM.Program) : Program := deterministic startup ++ highDdfCode 186

private theorem ddf_sites (startup : FieldRAM.Program) (len : startup.length=186) :
    Seed.Covers (RandomFieldRAM.deterministicCode (ddfWithPrefix startup)) 0 startup ∧
    Placed (ddfWithPrefix startup) 186 (highDdfCode 186) := by
  have both : Placed (ddfWithPrefix startup) 0 (deterministic startup ++ highDdfCode 186) := by
    intro j _; rw [Nat.zero_add]; rfl
  obtain ⟨first,rest⟩ := placed_append both
  refine ⟨?_,by simpa only [Nat.zero_add,deterministic,List.length_map,len] using rest⟩
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  exact det_fetch (placed_det first (List.getElem?_eq_getElem hi))

attribute [local irreducible] FieldRAM.run

/-- A single code and constant work for every squarefree monic input over every finite field. -/
theorem fast_ddf_algorithm :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Squarefree f → 0 < f.natDegree →
        ∃ (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)),
          factorizationOutput out factors ∧ distinctDegreeDecomposition f factors ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
            (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
            (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  let tape := ddfWithPrefix Seed.startCode
  let code := RandomFieldRAM.deterministicCode tape
  refine ⟨publicDdfTape code,300,by decide,?_⟩
  intro F _ _ f hm sq hd
  classical
  let d := f.natDegree
  let q := Fintype.card F
  let m := d.sqrt+2
  let I := polynomialInput [m,q] [f]
  let D : DdfLoop F := ⟨f,hm,sq,hd⟩
  obtain ⟨start,body⟩ := ddf_sites Seed.startCode Seed.startCode_length
  obtain ⟨t,pc,live,count,one,block,_,regs,banks,fee,room,empty⟩ :=
    Seed.seed_sqrt_run code f m q hm hd Fintype.card_pos start
  let s := FieldRAM.run code I t
  obtain ⟨n,L,halt,encoded,correct,fees,space⟩ :=
    high_ddf_run D tape I t 186 s body rfl pc live count one block regs banks empty
  let z := FieldRAM.run code I (t+n)
  refine ⟨FieldRAM.readOutput z,L,encoded,correct,ddf_public_input code q f _ _ _ ?_⟩
  refine ⟨t+n,z.fieldOps,z.fieldSpace,⟨halt,rfl,rfl,rfl⟩,?_,?_⟩
  · change z.fieldOps ≤ s.fieldOps+272*d^3 at fees
    change s.fieldOps=(if d=1 then 1 else 0)+q.size*(8*d*d) at fee
    change z.fieldOps ≤ 300*(d^3+d^2*q.size)
    have pos : 0<d := hd
    have cube : 1≤d^3 := Nat.one_le_pow _ _ pos
    have small : (if d=1 then 1 else 0) ≤ 1 := by split <;> omega
    nlinarith
  · change z.fieldSpace ≤ max s.fieldSpace (74*d*(d.sqrt+1)) at space
    change s.fieldSpace ≤ 9*d+3 at room
    change z.fieldSpace ≤ I.fields.length+300*d*(d.sqrt+1)
    have pos : 0<d := hd
    have more : d ≤ d*(d.sqrt+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact space.trans (max_le (by nlinarith) (by nlinarith))

end ANTLocal.Ch20.FastFactor
