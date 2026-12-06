/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Commit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Rounds

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Proposal
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def chargeRate (d q : ℕ) : ℕ := 68*d*max 1 (Nat.size q)
def roundCharge (d q : ℕ) : ℕ := 76*d^2*max 1 (Nat.size q)

noncomputable def passResult (v : F[X]) (prior pending born : List F[X]) : List F[X] :=
  (prior++pending.map (firstPiece v))++(born++(pending.map (extraPiece v)).flatten)

theorem passResult_length (v : F[X]) (prior pending born : List F[X]) :
    (passResult v prior pending born).length =
      (prior++pending++born).length+((pending.map (extraPiece v)).flatten).length := by
  simp [passResult,List.length_append,Nat.add_assoc]

theorem passResult_strict (v : F[X]) (xs : List F[X]) (gain : ∃ p∈xs, Proper v p) :
    xs.length < (passResult v [] xs []).length := by
  have existsExtra : ((xs.map (extraPiece v)).flatten).length>0 := by
    obtain ⟨p,hp,proper⟩ := gain
    have flag : p/trialLeft v p ∈ (xs.map (extraPiece v)).flatten := by
      apply List.mem_flatten.mpr
      exact ⟨extraPiece v p,List.mem_map.mpr ⟨p,hp,rfl⟩,by simp [extraPiece,proper]⟩
    cases h : (xs.map (extraPiece v)).flatten <;> simp_all
  rw [passResult_length]
  simp only [List.nil_append,List.append_nil]
  omega

theorem passResult_cons (v : F[X]) (prior pending born : List F[X]) (p : F[X]) :
    passResult v prior (p::pending) born =
      passResult v (prior++[firstPiece v p]) pending (born++extraPiece v p) := by
  simp [passResult,List.append_assoc]

def ExecutesBlockWithin (charge : ℕ → ℕ) {r : ℕ} (P : Program) (pass : ℕ) (f : F[X]) (g : Fin r → F[X]) : Prop :=
  ∀ (v p : F[X]) (s : State F) (n limit : ℕ) (prior tail : List F[X]),
    LiveAt f g s pass prior.length (prior++p::tail) →
    BlockAgenda f (prior++p::tail) → s.naturals passLimitReg=limit → prior.length < limit →
    SampleLoaded s f.natDegree v →
    ∃ ticks z,
      continueCountedKernel P ticks (s,n)=PMF.pure (z,n) ∧
      LiveAt f g z pass (prior++[firstPiece v p]).length
        ((prior++[firstPiece v p])++(tail++extraPiece v p)) ∧
      z.naturals passLimitReg=limit ∧ SampleLoaded z f.natDegree v ∧
      z.fieldOps ≤ s.fieldOps+charge p.natDegree

def ExecutesBlock {r : ℕ} (P : Program) (pass : ℕ) (f : F[X]) (g : Fin r → F[X]) : Prop :=
  ExecutesBlockWithin (fun e => chargeRate f.natDegree (Fintype.card F)*e) P pass f g

theorem atPc {r : ℕ} {f : F[X]} {g : Fin r → F[X]} {s : State F} {pc done : ℕ}
    {parts : List F[X]} (live : LiveAt f g s pc done parts) (target : ℕ) :
    LiveAt f g {s with pc:=target} target done parts := by
  refine ⟨rfl,live.live,live.controls.transport (fun _ _ => rfl),live.basis.frame (fun _ _ => rfl)
    (fun _ _ => rfl),?_,live.gap,live.width,live.parity,⟨live.memory.naturals,live.memory.fields⟩,live.space⟩
  intro i hi
  exact (live.pool i hi).frame rfl (fun _ _ => rfl)

theorem run_pass_within (charge : ℕ → ℕ) {r : ℕ} (P : Program) (pass head : ℕ) (f : F[X]) (g : Fin r → F[X])
    (loc : Placed P pass (passPrepareCode pass head)) (body : ExecutesBlockWithin charge P pass f g)
    (v : F[X]) (n limit : ℕ) (prior pending born : List F[X]) (s : State F)
    (live : LiveAt f g s pass prior.length (prior++pending++born))
    (agenda : BlockAgenda f (prior++pending++born))
    (slotLimit : s.naturals passLimitReg=limit)
    (count : prior.length+pending.length=limit) (sample : SampleLoaded s f.natDegree v) :
    let parts := passResult v prior pending born
    ∃ ticks z, continueCountedKernel P ticks (s,n)=PMF.pure (z,n) ∧
      LiveAt f g z head limit parts ∧ BlockAgenda f parts ∧
      z.fieldOps ≤ s.fieldOps+(pending.map fun h => charge h.natDegree).sum := by
  induction pending generalizing prior born s with
  | nil =>
    have stop : s.naturals doneReg=s.naturals passLimitReg := by
      rw [live.controls.done,slotLimit]
      simpa using count
    let z : State F := {s with pc:=head}
    have path : DetPath P s z 1 := pass_exit P pass head s loc live.here live.live stop
    have now : LiveAt f g z head limit (passResult v prior [] born) := by
      have kept := atPc live head
      simpa [passResult,show prior.length=limit from by simpa using count] using kept
    exact ⟨1,z,path.counted n,now,by simpa [passResult] using agenda,by simp [z]⟩
  | cons p pending ih =>
    have fewer : prior.length < limit := by simp at count; omega
    have enter : LiveAt f g s pass prior.length (prior++p::(pending++born)) := by
      simpa [List.append_assoc] using live
    have entered : BlockAgenda f (prior++p::(pending++born)) := by
      simpa [List.append_assoc] using agenda
    obtain ⟨a,mid,one,midLive,midLimit,midSample,used⟩ :=
      body v p s n limit prior (pending++born) enter entered slotLimit fewer sample
    let done := prior++[firstPiece v p]
    let extra := born++extraPiece v p
    have inOrder : LiveAt f g mid pass done.length (done++pending++extra) := by
      simpa [done,extra,List.append_assoc] using midLive
    have midAgenda : BlockAgenda f (done++pending++extra) := by
      simpa [done,extra,List.append_assoc] using agenda_pieces (v:=v) entered
    have exactCount : done.length+pending.length=limit := by
      simp [done,List.length_append] at count ⊢
      omega
    obtain ⟨b,z,later,finished,result,charge⟩ :=
      ih done extra mid inOrder midAgenda midLimit exactCount midSample
    refine ⟨a+b,z,?_,?_,?_,?_⟩
    · rw [continuation_add,one,PMF.pure_bind,later]
    · simpa only [passResult_cons,done,extra] using finished
    · simpa only [passResult_cons,done,extra] using result
    · simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega

theorem run_pass {r : ℕ} (P : Program) (pass head : ℕ) (f : F[X]) (g : Fin r → F[X])
    (loc : Placed P pass (passPrepareCode pass head)) (body : ExecutesBlock P pass f g)
    (v : F[X]) (n limit : ℕ) (prior pending born : List F[X]) (s : State F)
    (live : LiveAt f g s pass prior.length (prior++pending++born))
    (agenda : BlockAgenda f (prior++pending++born))
    (slotLimit : s.naturals passLimitReg=limit)
    (count : prior.length+pending.length=limit) (sample : SampleLoaded s f.natDegree v) :
    let parts := passResult v prior pending born
    ∃ ticks z, continueCountedKernel P ticks (s,n)=PMF.pure (z,n) ∧
      LiveAt f g z head limit parts ∧ BlockAgenda f parts ∧
      z.fieldOps ≤ s.fieldOps+chargeRate f.natDegree (Fintype.card F)*(pending.map natDegree).sum := by
  simpa only [List.sum_map_mul_left] using
    run_pass_within (fun e => chargeRate f.natDegree (Fintype.card F)*e) P pass head f g
      loc body v n limit prior pending born s live agenda slotLimit count sample

end ANTLocal.Ch20.Berlekamp.B2Machine
end
