/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Factorization
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PairExpectation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.DyadicPotential
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.AgendaBudget

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial UniqueFactorizationMonoid ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop
open ANTLocal.Ch20.EDFAccounting ANTLocal.Ch20.Berlekamp.Probability
open scoped ENNReal Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The proof can decode the unique current list without recording any
additional mathematical data in the actual machine's registers. -/
noncomputable def decodedBlocks {r : ℕ} (f : F[X]) (g : Fin r→F[X]) (s : State F) : List F[X] :=
  if h : ∃ d ps, LiveAt f g s headAt d ps then Classical.choose (Classical.choose_spec h) else []

theorem decodedBlocks_live {r d : ℕ} {f : F[X]} {g : Fin r→F[X]} {s : State F} {ps : List F[X]}
    (h : LiveAt f g s headAt d ps) : decodedBlocks f g s=ps := by
  classical
  have existsLive : ∃ d ps, LiveAt f g s headAt d ps := ⟨d,ps,h⟩
  rw [decodedBlocks,dif_pos existsLive]
  have known := Classical.choose_spec (Classical.choose_spec existsLive)
  exact known.pool.unique h.pool (known.controls.total.symm.trans h.controls.total)

noncomputable def refinedEnergy {ι : Type*} [Fintype ι] {r : ℕ}
    (p : ι→F[X]) (f : F[X]) (g : Fin r→F[X]) (z : State F × ℕ) : ℝ≥0∞ :=
  if z.1.status=.done then 0
  else 6*(roundCharge f.natDegree (Fintype.card F):ℝ≥0∞)*
    dyadicPotential (2*Nat.size r+1) (unresolvedPairs p (decodedBlocks f g z.1)).card

theorem refinedEnergy_live {ι : Type*} [Fintype ι] {r : ℕ}
    (p : ι→F[X]) {f : F[X]} {g : Fin r→F[X]} {s : State F} {d : ℕ} {ps : List F[X]}
    (h : LiveAt f g s headAt d ps) (n : ℕ) :
    refinedEnergy p f g (s,n)=6*(roundCharge f.natDegree (Fintype.card F):ℝ≥0∞)*
      dyadicPotential (2*Nat.size r+1) (unresolvedPairs p ps).card := by
  simp [refinedEnergy,h.live,decodedBlocks_live h]

theorem refined_finish_round {ι : Type*} [Fintype ι] (p : ι→F[X]) {r : ℕ}
    {f : F[X]} {g : Fin r→F[X]} {s : State F} {n done : ℕ} {parts : List F[X]}
    (live : LiveAt f g s headAt done parts) (agenda : BlockAgenda f parts)
    (mf : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hb : ValidBasis f g)
    (count : parts.length=r) :
    Nonempty (EDFRound b2Tape (Ready f g) (refinedEnergy p f g) countedCost (s,n)) := by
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
  have energy : refinedEnergy p f g (z,n)=0 := by simp [refinedEnergy,halted]
  have uncharged : countedCost (z,n)=countedCost (s,n) := by simp [countedCost,totalFieldOperations,ops,a]
  refine ⟨⟨PUnit,PMF.pure PUnit.unit,Set.toFinite _,1+t,fun _ => (z,n),fun _ => 0,fun _ => (z,n),
    by omega,by simpa only [PMF.pure_map] using (first.trans ran).counted n,fun _ _ => rfl,
    fun _ _ => .inl ⟨halted,space,checked⟩,fun _ _ still => False.elim (still halted),?_⟩⟩
  simpa [mean_pure,energy,uncharged] using
    (show countedCost (s,n) ≤ countedCost (s,n)+refinedEnergy p f g (s,n) from le_self_add)

set_option maxHeartbeats 2400000 in
theorem refined_factor_round {r : ℕ} {f : F[X]} {g : Fin r→F[X]}
    (p : Fin (normalizedFactors f).card→F[X])
    (monic : ∀ i, (p i).Monic) (irreducible : ∀ i, Irreducible (p i))
    (injective : Function.Injective p)
    (cover : ∀ b, b.Monic → Irreducible b → b∣f → ∃ i,p i=b)
    (e : (Fin r→F) ≃ (Fin (normalizedFactors f).card→F))
    (coords : ∀ a i, AdjoinRoot.mk (p i) (samplePolynomial g a) =
      algebraMap F (AdjoinRoot (p i)) (e a i))
    {s : State F} {n done : ℕ} {parts : List F[X]}
    (live : LiveAt f g s headAt done parts) (agenda : BlockAgenda f parts)
    (mf : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hb : ValidBasis f g)
    (more : parts.length < r) :
    Nonempty (EDFRound b2Tape (Ready f g) (refinedEnergy p f g) countedCost (s,n)) := by
  classical
  let draw := PMF.uniformOfFintype (Fin r→F)
  let D := f.natDegree
  let q := Fintype.card F
  let rate := roundCharge D q
  let ls := 2*Nat.size r+1
  let finalParts (c : Fin r→F) := passResult (samplePolynomial g c) [] parts []
  let count := (unresolvedPairs p parts).card
  let nextCount (c : Fin r→F) := (unresolvedPairs p (finalParts c)).card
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
  · have nonempty : 0 < count := by
      by_contra! h
      have equal := (unresolvedPairs_card_zero_iff p monic irreducible injective cover mf sf hb agenda).mp
        (Nat.eq_zero_of_le_zero h)
      omega
    have bound : count ≤ r*r := by
      simpa [count,Fintype.card_fin,pow_two,←basis_factor_count mf sf hb] using unresolvedPairs_bound p parts
    have contraction : mean draw (fun c => (nextCount c:ℝ≥0∞)) ≤ (2/3:ℝ≥0∞)*(count:ℝ≥0∞) :=
      (unresolvedPairs_expected p agenda sf irreducible e coords).trans (mul_le_mul_right' fiveNinths_le_twoThirds _)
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
    rw [refinedEnergy_live p live n]
    have nextEnergy (c : Fin r→F) :
        refinedEnergy p f g (result c)=6*(rate:ℝ≥0∞)*dyadicPotential ls (nextCount c) :=
      refinedEnergy_live p (returned c) (n+r)
    change mean draw (fun c => countedCost (result c)+refinedEnergy p f g (result c)) ≤ _
    simp only [nextEnergy]
    exact dyadic_budget_drift draw nextCount (fun c => countedCost (result c)) ls count _ _
      nonempty (dyadic_size_bound r count bound) contraction budget

/-- The same B2 tape has a logarithmic factor-count bound by summing the
probabilities of the exact coordinate pairs that remain unresolved. -/
theorem b2Tape_refined {F : Type*} [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r→F[X])
    (mf : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hb : ValidBasis f g) :
    CountedRandomFieldRAM.LasVegasWithin b2Tape
      (polynomialInput [Fintype.card F,r] (f::List.ofFn g)) (CompleteFactorization f)
      (4096*max 1 (Nat.size r)*f.natDegree^2*max 1 (Nat.size (Fintype.card F))) (4096*(f.natDegree+1)^2) := by
  classical
  obtain ⟨p,product,good,unique,cop,cover⟩ := normalized_family f mf sf
  have monic (i : Fin (normalizedFactors f).card) := (good i).1
  have irred (i : Fin (normalizedFactors f).card) := (good i).2
  obtain ⟨e,coords⟩ := basis_coordinates p product irred cop hb
  let D := f.natDegree
  let q := Fintype.card F
  let B : ℕ := 4096*max 1 (Nat.size r)*D^2*max 1 (Nat.size q)
  let room := 4096*(D+1)^2
  let I := b2Input f g
  let E := refinedEnergy p f g
  have step (u : State F × ℕ) (h : Ready f g u) (ongoing : u.1.status≠.done) :
      Nonempty (EDFRound b2Tape (Ready f g) E countedCost u) := by
    rcases u with ⟨s,n⟩
    rcases h with closed | ⟨done,parts,live,agenda⟩
    · exact False.elim (ongoing closed.1)
    · rcases eq_or_lt_of_le (r_from_agenda agenda mf sf hb) with eq|lt
      · exact refined_finish_round p (n:=n) live agenda mf sf pos hb eq
      · exact refined_factor_round p monic irred unique cover e coords (n:=n) live agenda mf sf pos hb lt
  obtain ⟨T,ready,done,progress,drift⟩ := makeRounds b2Tape (Ready f g) E countedCost step
  obtain ⟨entry,s,init,live,free⟩ := start_run mf sf pos hb
  have initReady : T.Ready (s,0) := by
    rw [ready]
    exact .inr ⟨0,[f],live,BlockAgenda.initial mf pos⟩
  have safe (u : State F × ℕ) (h : T.Ready u) :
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
    have energy := refinedEnergy_live p live 0
    change E (s,0)=6*(roundCharge D q:ℝ≥0∞)*
      dyadicPotential (2*Nat.size r+1) (unresolvedPairs p [f]).card at energy
    rw [nil,zero_add,energy]
    have levels : 2*Nat.size r+1 ≤ 3*max 1 (Nat.size r) := by
      have h1 : 1≤ max 1 (Nat.size r) := le_max_left _ _
      have h2 : Nat.size r≤ max 1 (Nat.size r) := le_max_right _ _
      omega
    have natural : 6*roundCharge D q*(2*Nat.size r+1) ≤ B := by
      unfold roundCharge B
      calc
        _ = 456*(2*Nat.size r+1)*D^2*max 1 (Nat.size q) := by ring
        _ ≤ 456*(3*max 1 (Nat.size r))*D^2*max 1 (Nat.size q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ levels))
        _ = 1368*max 1 (Nat.size r)*D^2*max 1 (Nat.size q) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    refine (mul_le_mul_left' (dyadicPotential_le_levels _ _) _).trans ?_
    exact_mod_cast natural
  have extra (u : State F × ℕ) (_h : T.Ready u) : countedCost u ≤ countedCost u+(0:ℕ) := by simp
  simpa only [B,room,I,b2Input,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    counted_lasVegas_of_rounds b2Tape I T done entry (s,0) initReady init
      (CompleteFactorization f) (B:ℝ≥0∞) (ENNReal.natCast_ne_top _) room safe E drift budget
      countedCost progress 0 extra

end ANTLocal.Ch20.Berlekamp.B2Machine
end
