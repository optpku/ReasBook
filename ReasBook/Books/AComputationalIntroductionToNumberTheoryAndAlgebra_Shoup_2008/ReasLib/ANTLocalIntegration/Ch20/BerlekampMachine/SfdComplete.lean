/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdBudget
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseComplete
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankCertified
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation Polynomial EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

def SfdRandomAt (body : FieldRAM.Program) := oddFinish body+26
def SfdReturnAt (body : FieldRAM.Program) := SfdRandomAt body+4*combinedTape.length
def sfdFactoringTape (body : FieldRAM.Program) : Program := readyCode body (SfdRandomAt body) ++
   (randomBank (SfdRandomAt body) (SfdReturnAt body) combinedTape ++ Tag.postCode (SfdReturnAt body))

private theorem entry_length (body : FieldRAM.Program) (go : ℕ) : (readyCode body go).length=SfdRandomAt body := by
  simp only [readyCode,oddPrefix,List.length_append,List.length_singleton,Odd.bankCode_length]
  change 11+(1+8*(RandomFieldRAM.deterministicCode (closedRadical body)).length)+26=_
  unfold SfdRandomAt oddFinish
  omega

private theorem sites (body : FieldRAM.Program) :
    Placed (sfdFactoringTape body) 0 (readyCode body (SfdRandomAt body)) ∧
    Placed (sfdFactoringTape body) (SfdRandomAt body) (randomBank (SfdRandomAt body) (SfdReturnAt body) combinedTape) ∧
    Placed (sfdFactoringTape body) (SfdReturnAt body) (Tag.postCode (SfdReturnAt body)) := by
  have whole : Placed (sfdFactoringTape body) 0 (sfdFactoringTape body) := by intro i _;simp
  obtain ⟨pre,rest⟩ := placed_append whole
  obtain ⟨call,post⟩ := placed_append rest
  exact ⟨pre,by simpa only [Nat.zero_add,entry_length] using call,
    by simpa only [Nat.zero_add,entry_length,randomBank_length,SfdReturnAt] using post⟩

/-- SFD, generation of the radical, full Berlekamp basis computation, randomized
splitting, recovery of multiplicities and dense tagged output are successive
regions of one finite program on the original public polynomial input. -/
theorem sfd_verified :
    ∃ (P : RandomFieldRAM.Program) (K : ℕ), 0 < K ∧
    ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
      let D := f.natDegree
      CountedRandomFieldRAM.LasVegasWithin P (polynomialInput [Fintype.card F] [f]) (FullFactorization f)
        (K*(D^3+D^2*Nat.size D*Nat.size (Fintype.card F))) (K*(D+1)^2) := by
  classical
  obtain ⟨body,C,cpos,setup⟩ := sfd_random_entry
  let P := sfdFactoringTape body
  let base := SfdRandomAt body
  let ret := SfdReturnAt body
  refine ⟨P,sfdEnvelope C,by unfold sfdEnvelope;omega,?_⟩
  intro F _ _ f monic positive
  let q := Fintype.card F
  let D := f.natDegree
  let J := polynomialInput [q] [f]
  obtain ⟨pre,call,post⟩ := sites body
  obtain ⟨entry,s,t,bs,before,sfd,saved,enc⟩ := setup P base ret pre f monic positive
  let R := squarefreeProduct bs
  let d := R.natDegree
  let I := polynomialInput [q] [R]
  let cap := max s.fieldSpace (4*(D+1))
  let K := sfdEnvelope C
  let work := 8192*(d+1)^2
  let inner := 8192*factorWork d q
  let room := K*(D+1)^2
  let extra := Tag.postCharge D
  obtain ⟨rm,rs,rp,small,_⟩ := radical_spec bs sfd positive
  have vt : CountedRandomFieldRAM.LasVegasWithin combinedTape I (CompleteFactorization R) (inner:ℝ≥0∞) work := by
    simpa only [inner,factorWork,work,q,d,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using (combined_verified R rm rs rp).1
  have tcost : t.fieldOps=s.fieldOps := by simpa only [withPriorCharge,FieldRAM.initial,Nat.zero_add] using enc.cost
  have bank : Banked base ret cap (fun i => s.naturals (oddCell i)) (fun i => s.fields (oddCell i))
      (withPriorCharge t.fieldOps (FieldRAM.initial I)) t := by rw [tcost];exact enc
  have roomJ : J.fields.length=D+1 := by simp [J,polynomialInput,polynomialCoefficients,D]
  have roomI : I.fields.length=d+1 := by simp [I,polynomialInput,polynomialCoefficients,d]
  obtain ⟨fit,maximum⟩ := preprocessing_room C D d s.fieldSpace small saved.space
  change max cap (2*((d+1)+work)) ≤ 2*Tag.postCap C D at fit
  change 2*Tag.postCap C D ≤ D+1+room at maximum
  have totalRoom : max cap (2*(I.fields.length+work)) ≤ J.fields.length+room := by rw [roomI,roomJ];exact fit.trans maximum
  have calcRun := certified_random_call_reachable combinedTape P I J (CompleteFactorization R) (FullFactorization f)
    (inner:ℝ≥0∞) work room extra base ret cap vt call before bank totalRoom (by
      intro n v reach done result u finite _ encoded
      have vAllowed : v.1∈(RandomFieldRAM.run combinedTape I n).support := by
        rw [←erase_counted_run combinedTape I n,PMF.support_map];exact ⟨v,reach,rfl⟩
      have vSpace := vt.1.2.2.2 n v.1 vAllowed
      have safe : u.fieldSpace ≤ 2*Tag.postCap C D := by
        apply encoded.space.trans
        apply le_trans _ fit
        rw [←roomI]
        exact max_le_max_left _ (Nat.mul_le_mul_left 2 vSpace)
      obtain ⟨xs,prod,good,uniq,store⟩ := Tag.of_return f bs s v.1 u _ ret cap base C t.fieldOps saved encoded result
      have upc : u.pc=ret := by simpa only [withPriorCharge,done,if_pos] using encoded.pc
      obtain ⟨k,z,path,halt,out,used,sp⟩ := Tag.complete_output P ret C f bs xs u post upc encoded.live finite safe
        positive sfd prod good uniq store
      have co := encoded.cost
      change u.fieldOps=v.1.fieldOps+t.fieldOps at co
      refine ⟨k,z,path,halt,out,?_,sp.trans ?_⟩
      · change z.fieldOps ≤ v.1.fieldOps+t.fieldOps+Tag.postCharge D
        simpa only [co] using used
      · rw [roomJ];exact maximum)
  have budget := preprocessing_budget C D d q t.fieldOps positive small (tcost.trans_le saved.cost)
  have bound : (t.fieldOps:ℝ≥0∞)+(inner:ℝ≥0∞)+(extra:ℝ≥0∞) ≤ (K*factorWork D q:ℕ) := by exact_mod_cast budget
  obtain ⟨⟨stopped,correct,ops,storage⟩,draws⟩ := calcRun
  have cert : CountedRandomFieldRAM.LasVegasWithin P J (FullFactorization f) ((K*factorWork D q:ℕ):ℝ≥0∞) room :=
    ⟨⟨stopped,correct,ops.trans bound,storage⟩,draws.trans bound⟩
  simpa only [J,K,q,D,factorWork,room,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using cert
end ANTLocal.Ch20.Berlekamp.Handoff
end
