/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankPrefix
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine ANTLocal.Ch19 Proposal Proposal.TrialAccounting

private theorem frozen {F : Type*} [Field F] {P : Program} {s z : State F} {n : ℕ}
    (p : DetPath P s z n) (halted : s.status≠.running) : z=s := by
  induction p with
  | nil => rfl
  | cons _ tick _ ih => simp [FieldRAM.step,halted] at tick;subst_vars;exact ih halted

/-- A deterministic suffix of a random tape is also a deterministic suffix of
its compiled bank, ending as soon as the source halt returns to the caller. -/
theorem bank_det_path {F : Type*} [Field F] (body P : Program) {e r cap : ℕ}
    {kn : ℕ → ℕ} {kf : ℕ → F} {s t out : State F} {n : ℕ}
    (loc : Placed P e (randomBank e r body)) (enc : Banked e r cap kn kf s t)
    (path : DetPath body s out n) (valid : out.status≠.fault) :
    ∃ ticks z, ticks≤4*n ∧ DetPath P t z ticks ∧ Banked e r cap kn kf out z := by
  induction path generalizing t with
  | nil => exact ⟨0,t,le_rfl,.nil t,enc⟩
  | @cons a b c n op fetch tick rest ih =>
    by_cases go : a.status=.running
    · have ok : (FieldRAM.step (RandomFieldRAM.deterministicCode body) a).status≠.fault := by
        rw [tick];intro bad
        have finish:=frozen rest (show b.status≠.running by rw [bad];decide)
        exact valid (finish ▸ bad)
      obtain ⟨u,p,corr⟩:=bank_step_at _ P (det_fetch fetch) (random_block_site body loc fetch) enc go ok
      rw [tick] at corr
      obtain ⟨ticks,z,le,path,h⟩:=ih corr valid
      exact ⟨4+ticks,z,by omega,p.trans path,h⟩
    · have eq := frozen (DetPath.cons fetch tick rest) go
      subst c;exact ⟨0,t,Nat.zero_le _,.nil t,enc⟩

private theorem pure_of_support {A : Type*} (p : PMF A) (a : A)
    (h : ∀ x∈p.support,x=a) : p=PMF.pure a := by
  classical
  obtain ⟨v,hv⟩:=p.support_nonempty
  have ha : a∈p.support := h v hv ▸ hv
  have eq : p.support={a} := Set.Subset.antisymm (fun x hx ↦ h x hx) (by simpa using ha)
  ext x
  by_cases same : x=a
  · subst x;simpa using (p.apply_eq_one_iff a).mpr eq
  · have hx : x∉p.support := by rw [eq];simpa using same
    have z : p x=0 := by simpa [PMF.mem_support_iff] using hx
    simp [z,PMF.pure_apply,same]

theorem draws_nondecreasing {F : Type*} [Field F] [Fintype F] (P : Program)
    (n : ℕ) (s z : State F × ℕ) (hz : z∈(continueCountedKernel P n s).support) : s.2≤z.2 := by
  induction n generalizing z with
  | zero => change z∈(PMF.pure s).support at hz
            obtain rfl : z=s := by simpa using hz
            exact le_rfl
  | succ n ih =>
    rw [continuation_succ_right] at hz
    obtain ⟨u,hu,hz⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
    apply (ih u hu).trans
    unfold countedRandomStep at hz
    obtain ⟨v,_,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
    subst z
    dsimp only
    split
    · split <;> first | exact Nat.le_succ _ | exact le_rfl
    · exact le_rfl

/-- Equal draw counters at every endpoint force a truly deterministic trace:
a sampling instruction would already increase the draw counter by one. -/
theorem deterministic_of_pure_same_draws {F : Type*} [Field F] [Fintype F] (P : Program)
    (fuel : ℕ) (s z : State F) (draws : ℕ)
    (h : continueCountedKernel P fuel (s,draws)=PMF.pure (z,draws))
    (safe : z.status≠.fault) :
    ∃ n, n≤fuel ∧ DetPath P s z n := by
  classical
  induction fuel generalizing s with
  | zero =>
    have inc : (s,draws)∈(PMF.pure (z,draws)).support := h ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
    have eq : (s,draws)=(z,draws) := by simpa using inc
    have eq' : s=z := congrArg Prod.fst eq
    subst z; exact ⟨0,le_rfl,.nil _⟩
  | succ n ih =>
    rw [continuation_succ_left] at h
    have nextPure (u) (hu : u∈(countedRandomStep P (s,draws)).support) :
        continueCountedKernel P n u = PMF.pure (z,draws) := by
      apply pure_of_support
      intro v hv
      have belongs := (PMF.mem_support_bind_iff _ _ _).mpr ⟨u,hu,hv⟩
      rw [h] at belongs
      simpa using belongs
    by_cases live : s.status=.running
    · cases atPC : P[s.pc]? with
      | none =>
        let b:=FieldRAM.step (RandomFieldRAM.deterministicCode P) s
        have law : countedRandomStep P (s,draws)=PMF.pure (b,draws) := by
          simp [b,countedRandomStep,RandomFieldRAM.step,live,atPC,PMF.pure_map]
        have bad : b.status=.fault := by
          simp [b,FieldRAM.step,live,RandomFieldRAM.deterministicCode,List.getElem?_map,atPC]
        have next:=nextPure (b,draws) (by rw [law];simp)
        obtain ⟨_,_,p⟩:=ih b next
        have eq := frozen p (show b.status≠.running by rw [bad];decide)
        exact False.elim (safe (eq ▸ bad))
      | some instr =>
        cases instr with
        | deterministic op =>
          let b:=FieldRAM.step (RandomFieldRAM.deterministicCode P) s
          have law := counted_det s draws (show P[s.pc]?=some (det op) from atPC)
          have next:=nextPure (b,draws) (by rw [law];simp [b])
          obtain ⟨k,le,p⟩ := ih b next
          exact ⟨k+1,by omega,.cons atPC rfl p⟩
        | uniform addr =>
          let b:=FieldRAM.nextField s (s.naturals addr) (0:F) [] 0
          have law : countedRandomStep P (s,draws)=(PMF.uniformOfFintype F).map
              (fun x ↦ (FieldRAM.nextField s (s.naturals addr) x [] 0,draws+1)) := by
            simp [countedRandomStep,RandomFieldRAM.step,live,atPC,PMF.map_comp,Function.comp_def]
          have next:=nextPure (b,draws+1) (by rw [law,PMF.support_map];exact ⟨0,by simp,rfl⟩)
          have hn : (z,draws)∈(continueCountedKernel P n (b,draws+1)).support := by rw [next];simp
          have mono := draws_nondecreasing P n (b,draws+1) (z,draws) hn
          exact False.elim (by simpa using mono)
    · have law : countedRandomStep P (s,draws)=PMF.pure (s,draws) := by
        simp [countedRandomStep,RandomFieldRAM.step,live,PMF.pure_map]
      have next:=nextPure (s,draws) (by rw [law];simp)
      obtain ⟨k,le,p⟩ := ih s next
      exact ⟨k,by omega,p⟩

end ANTLocal.Ch20.Berlekamp.Handoff
