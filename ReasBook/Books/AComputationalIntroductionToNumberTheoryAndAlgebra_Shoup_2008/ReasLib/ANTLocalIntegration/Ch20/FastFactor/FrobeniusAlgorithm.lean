/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusCertificate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeedStart

@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation

/-- Exercise 20.13(b). A uniform actual RAM tape computes the two Frobenius-power lists
with cubic field-operation cost plus the initial binary powering and subquadratic workspace. -/
theorem frobenius_tables_algorithm (A : ℕ) (_ : 0<A) :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ (f : F[X]) (m : ℕ),
        f.Monic → 0<f.natDegree → 0<m → m≤A*(Nat.sqrt f.natDegree+1) →
        let exps := (List.range (m-1)).map (fun i => i+1) ++ (List.range (m-1)).map (fun i => (i+1)*m)
        ∃ (out : FieldRAM.Output F) (b : List F[X]), b.length=exps.length ∧
          out.naturals=b.map (fun g => g.natDegree+1) ∧ out.fields=(b.map polynomialCoefficients).flatten ∧
          (∀ i : Fin b.length, (b.get i).degree<f.degree ∧
            AdjoinRoot.mk f (b.get i)=(AdjoinRoot.root f)^(Fintype.card F^(exps[i.val]?.getD 0))) ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [m,Fintype.card F] [f]) out
            (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
            (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  let tape := tablesWithPrefix Seed.startCode
  let code := RandomFieldRAM.deterministicCode tape
  refine ⟨code,128*(A+1),by omega,?_⟩
  intro F _ _ f m hm hd mpos bound
  obtain ⟨start,site⟩ := tablesWithPrefix_sites Seed.startCode Seed.startCode_length
  let q := Fintype.card F
  obtain ⟨t,pc,live,count,one,block,_,reg,banks,price,room,empty⟩ :=
    Seed.seed_sqrt_run code f m q hm hd Fintype.card_pos start
  exact tables_after_startup tape A t m f hm hd mpos bound site
    pc live count one block reg banks price room empty

end ANTLocal.Ch20.FastFactor
end
