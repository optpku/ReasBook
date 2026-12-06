/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Sampling
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.FinishPack
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Mean

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop
open ANTLocal.Ch20.EDFAccounting
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F]

def Ready {r : ℕ} (f : F[X]) (g : Fin r→F[X]) (z : State F × ℕ) : Prop :=
  (z.1.status=.done ∧ z.1.fieldSpace ≤ maxSpace f.natDegree ∧ CompleteFactorization f (FieldRAM.readOutput z.1)) ∨
    ∃ done parts, LiveAt f g z.1 headAt done parts ∧ BlockAgenda f parts

noncomputable def potential (r d q : ℕ) (z : State F × ℕ) : ℝ≥0∞ :=
  if z.1.status=.done then 0 else 3*(roundCharge d q:ℝ≥0∞)*((r-z.1.naturals totalReg:ℕ):ℝ≥0∞)

theorem potential_live {r : ℕ} {f : F[X]} {g : Fin r→F[X]}
    {s : State F} {done : ℕ} {parts : List F[X]} (live : LiveAt f g s headAt done parts) (n : ℕ) :
    potential r f.natDegree (Fintype.card F) (s,n) =
      3*(roundCharge f.natDegree (Fintype.card F):ℝ≥0∞)*((r-parts.length:ℕ):ℝ≥0∞) := by
  simp [potential,live.live,live.controls.total]

theorem finish_round {r : ℕ} {f : F[X]} {g : Fin r→F[X]}
    [DecidableEq F] {s : State F} {n done : ℕ} {parts : List F[X]}
    (live : LiveAt f g s headAt done parts) (agenda : BlockAgenda f parts)
    (mf : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hb : ValidBasis f g)
    (count : parts.length=r) :
    Nonempty (EDFRound b2Tape (Ready f g) (potential r f.natDegree (Fintype.card F)) countedCost (s,n)) := by
  let a : State F := {s with pc:=finishAt}
  have first : DetPath b2Tape s a 1 := head_to_finish b2Tape headAt finishAt s b2Tape_sites.head
    live.here live.live ((live.controls.total.trans count).trans live.controls.common.symm)
  have moved := atPc live finishAt
  obtain ⟨t,z,ran,positive,halted,ops,bound,output⟩ := finish_run b2Tape finishAt r (Fintype.card F) done
    f parts a b2Tape_sites.finish rfl moved.live moved.controls moved.pool agenda pos
  have checked : CompleteFactorization f (FieldRAM.readOutput z) :=
    output.symm ▸ agenda.finalSpec_of_basis mf sf hb count
  have space : z.fieldSpace ≤ maxSpace f.natDegree := bound.trans (max_le live.space
    ((Nat.mul_le_mul_right _ (by omega)).trans (poolBelowBudget agenda)))
  have energy : potential r f.natDegree (Fintype.card F) (z,n)=0 := by simp [potential,halted]
  have uncharged : countedCost (z,n)=countedCost (s,n) := by simp [countedCost,totalFieldOperations,ops,a]
  refine ⟨⟨PUnit,PMF.pure PUnit.unit,Set.toFinite _,1+t,fun _ => (z,n),fun _ => 0,fun _ => (z,n),
    by omega,by simpa only [PMF.pure_map] using (first.trans ran).counted n,fun _ _ => rfl,
    fun _ _ => .inl ⟨halted,space,checked⟩,fun _ _ still => False.elim (still halted),?_⟩⟩
  simpa [mean_pure,energy,uncharged] using
    (show countedCost (s,n) ≤ countedCost (s,n)+potential r f.natDegree (Fintype.card F) (s,n) from le_self_add)

theorem basis_round_charge {r : ℕ} {f : F[X]} {g : Fin r→F[X]} (mf : f.Monic)
    (pos : 0 < f.natDegree) (hb : ValidBasis f g) (rle : r ≤ f.natDegree) :
    2*(rowOffset g (f.natDegree+1) r-(f.natDegree+1))+r+
      chargeRate f.natDegree (Fintype.card F)*f.natDegree ≤ roundCharge f.natDegree (Fintype.card F) := by
  let D := f.natDegree
  let L := max 1 (Nat.size (Fintype.card F))
  have widths (i : ℕ) (hi : i < r) : rowWidth g i ≤ D+1 :=
    (validBasis_row_width mf pos hb i hi).trans (Nat.le_succ _)
  have pre := counted_basis_charge_le g (D+1) widths
  have span := Nat.mul_le_mul_left (2*(D+1)+1) rle
  have Dsq : D ≤ D^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left D (show 1 ≤ D from pos)
  have simple : (2*(D+1)+1)*D ≤ 5*D^2 := by nlinarith
  have scaled := Nat.mul_le_mul_left (5*D^2) (show 1 ≤ L from le_max_left _ _)
  have term : 5*D^2+chargeRate D (Fintype.card F)*D ≤ roundCharge D (Fintype.card F) := by
    calc
      _ ≤ (5*D^2)*L+chargeRate D (Fintype.card F)*D := Nat.add_le_add_right (by simpa only [Nat.mul_one] using scaled) _
      _ = 73*D^2*L := by unfold chargeRate; dsimp only [L]; ring
      _ ≤ _ := by
        change 73*D^2*L ≤ 76*D^2*L
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact (Nat.add_le_add_right (pre.trans (span.trans simple)) _).trans term

set_option maxHeartbeats 2200000 in
theorem factor_round {r : ℕ} {f : F[X]} {g : Fin r→F[X]} [DecidableEq F]
    {s : State F} {n done : ℕ} {parts : List F[X]}
    (live : LiveAt f g s headAt done parts) (agenda : BlockAgenda f parts)
    (mf : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hb : ValidBasis f g)
    (more : parts.length < r) :
    Nonempty (EDFRound b2Tape (Ready f g) (potential r f.natDegree (Fintype.card F)) countedCost (s,n)) := by
  classical
  let draw := PMF.uniformOfFintype (Fin r→F)
  let D := f.natDegree
  let q := Fintype.card F
  let rate := roundCharge D q
  let finalParts (c : Fin r→F) := passResult (samplePolynomial g c) [] parts []
  obtain ⟨ticks,mid,positive,law,record⟩ := sampled_pass (n:=n) mf sf pos hb live more
  have block := certified_block b2Tape passAt headAt commitAt f g b2Tape_positive (by decide)
    b2Tape_sites.pass b2Tape_sites.trial b2Tape_sites.commit
  have finish (c : Fin r→F) := run_pass b2Tape passAt headAt f g b2Tape_sites.pass block
    (samplePolynomial g c) (n+r) parts.length [] parts [] (mid c)
    (by simpa using (record c).1) (by simpa using agenda) (record c).2.1 (by simp) (record c).2.2.1
  choose fuel out executed returned preserved used using finish
  let result (c : Fin r→F) := (out c,n+r)
  have endpoint (c : Fin r→F) : Ready f g (result c) :=
    .inr ⟨parts.length,finalParts c,returned c,preserved c⟩
  refine ⟨⟨Fin r→F,draw,Set.toFinite _,ticks,fun c => (mid c,n+r),fuel,result,positive,law,
    fun c _ => executed c,fun c _ => endpoint c,?_,?_⟩⟩
  · intro c _ _
    have rpos := r_positive mf sf hb pos
    have startCost : s.fieldOps+n+1 ≤ (mid c).fieldOps+(n+r) := by
      rw [(record c).2.2.2]
      omega
    have cast : countedCost (s,n)+1 ≤ countedCost (mid c,n+r) := by
      simpa only [countedCost,totalFieldOperations,Nat.cast_add,Nat.cast_one] using
        (show ((s.fieldOps+n+1:ℕ):ℝ≥0∞) ≤ (((mid c).fieldOps+(n+r):ℕ):ℝ≥0∞) by exact_mod_cast startCost)
    have stepped : result c∈(runPrefix (countedRandomStep b2Tape) (fuel c) (mid c,n+r)).support := by
      rw [runPrefix_eq_continuation,executed c]
      simp [result]
    exact cast.trans ((countedCost_observable b2Tape).prefix (fuel c) stepped)
  · obtain ⟨b,hbpart,composite⟩ := agenda.reducible_slot mf sf hb more
    let good (c : Fin r→F) := Proper (samplePolynomial g c) b
    have bf := agenda.positive b hbpart
    have failure : mean draw (fun c => if good c then 0 else 1) ≤ (2/3:ℝ≥0∞) := by
      have h := reducible_failure_mean mf sf hb bf.1 bf.2 (agenda.dvd hbpart) composite
        (fun a => (splitter F).comp (samplePolynomial g a)) (fun a => by simp)
      apply le_trans ?_ fiveNinths_le_twoThirds
      refine le_trans ?_ h
      apply le_of_eq
      dsimp only [draw]
      congr 1
      funext c
      by_cases ok : good c
      · have yes : 0 < (monicGCD ((splitter F).comp (samplePolynomial g c)) b).natDegree ∧
            0 < (b / monicGCD ((splitter F).comp (samplePolynomial g c)) b).natDegree := ok
        rw [if_pos ok,if_pos yes]
      · have no : ¬(0 < (monicGCD ((splitter F).comp (samplePolynomial g c)) b).natDegree ∧
            0 < (b / monicGCD ((splitter F).comp (samplePolynomial g c)) b).natDegree) := ok
        rw [if_neg ok,if_neg no]

    have budget (c : Fin r→F) : countedCost (result c) ≤ countedCost (s,n)+(rate:ℝ≥0∞) := by
      have bill := used c
      rw [agenda.totalDegree,(record c).2.2.2] at bill
      have cap := basis_round_charge mf pos hb (r_le_degree mf sf hb)
      change (out c).fieldOps ≤
        s.fieldOps+2*(rowOffset g (D+1) r-(D+1))+chargeRate D q*D at bill
      change 2*(rowOffset g (D+1) r-(D+1))+r+chargeRate D q*D ≤ rate at cap
      have sum : (out c).fieldOps+(n+r) ≤ s.fieldOps+n+rate := by omega
      simpa only [countedCost,totalFieldOperations,Nat.cast_add,result] using
        (show (((out c).fieldOps+(n+r):ℕ):ℝ≥0∞) ≤ ((s.fieldOps+n+rate:ℕ):ℝ≥0∞) by exact_mod_cast sum)
    have remain (c : Fin r→F) : r-(finalParts c).length ≤ r-parts.length := by
      have h := passResult_length (samplePolynomial g c) [] parts []
      simp only [List.nil_append,List.append_nil] at h
      exact Nat.sub_le_sub_left (by unfold finalParts; omega) _
    have smaller (c : Fin r→F) (success : good c) :
        r-(finalParts c).length < r-parts.length := by
      have advance := passResult_strict (samplePolynomial g c) parts ⟨b,hbpart,success⟩
      have upper := r_from_agenda (preserved c) mf sf hb
      change (finalParts c).length ≤ r at upper
      change parts.length < (finalParts c).length at advance
      omega
    rw [potential_live live n]
    have nextEnergy (c : Fin r→F) :
        potential r D q (result c)=3*(rate:ℝ≥0∞)*((r-(finalParts c).length:ℕ):ℝ≥0∞) :=
      potential_live (returned c) (n+r)
    change mean draw (fun c => countedCost (result c)+potential r D q (result c)) ≤ _
    simp only [nextEnergy]
    exact budget_drift draw good (fun c => countedCost (result c)) (fun c => r-(finalParts c).length)
      (r-parts.length) _ _ (by omega) budget remain smaller failure

/-- One fixed tape runs the basis sampler, performs a pass over the current
factor slots, and halts when the slots reach the dimension of the supplied basis. -/
theorem b2Tape_correct (r : ℕ) (f : F[X]) (g : Fin r→F[X]) (mf : f.Monic)
    (sf : Squarefree f) (pos : 0 < f.natDegree) (hb : ValidBasis f g) :
    CountedRandomFieldRAM.LasVegasWithin b2Tape
      (polynomialInput [Fintype.card F,r] (f::List.ofFn g)) (CompleteFactorization f)
      (1024*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F))) (1024*(f.natDegree+1)^2) := by
  classical
  let D := f.natDegree
  let q := Fintype.card F
  let B : ℕ := 1024*max 1 r*D^2*max 1 (Nat.size q)
  let room := 1024*(D+1)^2
  let I := b2Input f g
  let E := potential (F:=F) r D q
  have step (u : State F × ℕ) (h : Ready f g u) (ongoing : u.1.status≠.done) :
      Nonempty (EDFRound b2Tape (Ready f g) E countedCost u) := by
    rcases u with ⟨s,n⟩
    rcases h with closed | ⟨done,parts,live,agenda⟩
    · exact False.elim (ongoing closed.1)
    · rcases eq_or_lt_of_le (r_from_agenda agenda mf sf hb) with eq|lt
      · exact finish_round (n:=n) live agenda mf sf pos hb eq
      · exact factor_round (n:=n) live agenda mf sf pos hb lt
  obtain ⟨T,ready,done,progress,drift⟩ := makeRounds b2Tape (Ready f g) E countedCost step
  obtain ⟨entry,s,init,live,free⟩ := start_run mf sf pos hb
  have initReady : T.Ready (s,0) := by
    rw [ready]
    exact .inr ⟨0,[f],live,BlockAgenda.initial mf pos⟩
  have good (u : State F × ℕ) (h : T.Ready u) :
      u.1.fieldSpace ≤ I.fields.length+room ∧ (T.Done u → CompleteFactorization f (FieldRAM.readOutput u.1)) := by
    rw [ready] at h
    have le : maxSpace D ≤ I.fields.length+room := by
      have b : maxSpace D ≤ room := Nat.mul_le_mul_right _ (by decide)
      omega
    rcases h with ⟨_,space,output⟩|⟨_,_,active,_⟩
    · exact ⟨space.trans le,fun _ => output⟩
    · exact ⟨active.space.trans le,fun halted => nomatch active.live.symm.trans ((done u).mp halted)⟩
  have budget : countedCost (s,0)+E (s,0) ≤ (B:ℝ≥0∞) := by
    have nil : countedCost (s,0)=0 := by simp [countedCost,totalFieldOperations,free]
    have energy := potential_live live 0
    change E (s,0)=3*(roundCharge D q:ℝ≥0∞)*((r-1:ℕ):ℝ≥0∞) at energy
    rw [nil,zero_add,energy]
    have natural : 3*roundCharge D q*(r-1) ≤ B := by
      unfold roundCharge B
      have gain : r-1 ≤ max 1 r := (Nat.sub_le _ _).trans (le_max_right _ _)
      calc
        _ = 228*(r-1)*D^2*max 1 (Nat.size q) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) gain))
    exact_mod_cast natural
  have extra (u : State F × ℕ) (_h : T.Ready u) : countedCost u ≤ countedCost u+(0:ℕ) := by simp
  simpa only [B,room,I,b2Input,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    counted_lasVegas_of_rounds b2Tape I T done entry (s,0) initReady init
      (CompleteFactorization f) (B:ℝ≥0∞) (ENNReal.natCast_ne_top _) room good E drift budget
      countedCost progress 0 extra

end ANTLocal.Ch20.Berlekamp.B2Machine
end
