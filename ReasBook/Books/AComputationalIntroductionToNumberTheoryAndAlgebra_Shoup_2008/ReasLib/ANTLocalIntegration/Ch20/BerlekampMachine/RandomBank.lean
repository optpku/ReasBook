/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseIsolation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Rounds
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine ANTLocal.Ch19 Proposal Proposal.TrialAccounting

/-- One joint law witnesses both marginals and the memory/charge relation on
every possible draw. This avoids selecting a physical scratch state from a
virtual state reached by two different paths. -/
def Coupled {A B : Type*} (R : A → B → Prop) (p : PMF A) (q : PMF B) : Prop :=
  ∃ joint : PMF (A × B), joint.map Prod.fst=p ∧ joint.map Prod.snd=q ∧
    ∀ z∈joint.support, R z.1 z.2

theorem coupled_maps {A B V : Type*} (R : A → B → Prop) (p : PMF V)
    (f : V → A) (g : V → B) (good : ∀ x∈p.support, R (f x) (g x)) :
    Coupled R (p.map f) (p.map g) := by
  refine ⟨p.map (fun x ↦ (f x,g x)),?_,?_,?_⟩
  · simp only [PMF.map_comp,Function.comp_def]
  · simp only [PMF.map_comp,Function.comp_def]
  · rintro z hz
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact good x hx

theorem coupled_pure {A B : Type*} {R : A → B → Prop} {a : A} {b : B} (h : R a b) :
    Coupled R (PMF.pure a) (PMF.pure b) := by
  refine ⟨PMF.pure (a,b),PMF.pure_map _ _,PMF.pure_map _ _,?_⟩
  rintro z hz
  simpa only [show z=(a,b) by simpa using hz] using h

def randomBlock (entry resume : ℕ) : RandomFieldRAM.Instr → Program
  | .deterministic op => bankBlock entry resume op
  | .uniform addr => controlCode (doubleAddresses (addr,0,0)) ++ [.uniform 1]

def randomBank (entry resume : ℕ) (body : Program) : Program :=
  body.flatMap (randomBlock entry resume)

@[simp] theorem randomBlock_length (e r : ℕ) (op : RandomFieldRAM.Instr) :
    (randomBlock e r op).length=4 := by cases op <;> rfl

@[simp] theorem randomBank_length (e r : ℕ) (body : Program) :
    (randomBank e r body).length=4*body.length := by
  induction body with
  | nil => rfl
  | cons op tl ih => change (randomBlock e r op ++ randomBank e r tl).length=_
                     simp [ih,Nat.mul_add,Nat.add_comm]

theorem random_block_site {P : Program} {e r : ℕ} (body : Program)
    (loc : Placed P e (randomBank e r body)) {i : ℕ} {op : RandomFieldRAM.Instr}
    (fetch : body[i]?=some op) : Placed P (phasePc e i) (randomBlock e r op) := by
  suffices aux : ∀ (cs : Program) (j start : ℕ), cs[j]?=some op →
      Placed P start (randomBank e r cs) → Placed P (start+4*j) (randomBlock e r op) from
    aux body i e fetch loc
  intro cs
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    intro j start found all
    change Placed P start (randomBlock e r hd ++ randomBank e r tl) at all
    obtain ⟨head,tail⟩ := placed_append all
    cases j with
    | zero => simp at found; subst hd; simpa using head
    | succ j => have p:=ih j (start+4) (by simpa using found) (by simpa using tail)
                convert p using 1 <;> omega

private theorem random_draw {F : Type*} [Field F] [Fintype F] (P : Program) (s : State F) (d a : ℕ)
    (go : s.status=.running) (atPC : P[s.pc]?=some (.uniform a)) :
    countedRandomStep P (s,d)=(PMF.uniformOfFintype F).map (fun x ↦ (FieldRAM.nextField s (s.naturals a) x [] 0,d+1)) := by
  simp [countedRandomStep,RandomFieldRAM.step,go,atPC,PMF.map_comp,Function.comp_def]

private theorem even_write {α : Type*} (m v : ℕ → α) (read : ∀ i,m (evenCell i)=v i)
    (k i : ℕ) (x : α) :
    Function.update m (evenCell k) x (evenCell i)=Function.update v k x i := by
  by_cases h : i=k
  · subst i; simp
  · have h' : evenCell i ≠ evenCell k := by unfold evenCell;omega
    simp [Function.update_of_ne,h,h',read]

def BankPair {F : Type*} (e r cap offset : ℕ) (kn : ℕ → ℕ) (kf : ℕ → F)
    (s t : State F × ℕ) : Prop := Banked e r cap kn kf s.1 t.1 ∧ t.2=offset+s.2

/-- In a live source state exactly four physical instructions implement a
virtual instruction, including an independent uniform field draw. A virtual
halt returns to the caller. Existing accumulated draws are retained. -/
theorem random_bank_step {F : Type*} [Field F] [Fintype F] (body P : Program)
    {e r cap offset : ℕ} {kn : ℕ → ℕ} {kf : ℕ → F} {s t : State F × ℕ}
    (loc : Placed P e (randomBank e r body)) (h : BankPair e r cap offset kn kf s t)
    (go : s.1.status=.running)
    (safe : ∀ u∈(countedRandomStep body s).support,u.1.status≠.fault) :
    Coupled (BankPair e r cap offset kn kf)
      (countedRandomStep body s) (continueCountedKernel P 4 t) := by
  classical
  rcases s with ⟨s,draws⟩; rcases t with ⟨t,old⟩
  obtain ⟨pair,hd⟩:=h
  change s.status=.running at go
  change old=offset+draws at hd
  have pc : t.pc=phasePc e s.pc := by simpa [go] using pair.pc
  cases atPC : body[s.pc]? with
  | none =>
    have bad : (FieldRAM.step (RandomFieldRAM.deterministicCode body) s).status=.fault := by
      simp [FieldRAM.step,go,RandomFieldRAM.deterministicCode,List.getElem?_map,atPC]
    apply False.elim
    apply safe (FieldRAM.step (RandomFieldRAM.deterministicCode body) s,draws) _ bad
    simp [countedRandomStep,RandomFieldRAM.step,go,atPC]
  | some op =>
    have block:=random_block_site body loc atPC
    cases op with
    | deterministic op =>
      have v:=counted_det s draws (show body[s.pc]?=some (det op) from atPC)
      have clear : (FieldRAM.step (RandomFieldRAM.deterministicCode body) s).status≠.fault :=
        safe (FieldRAM.step (RandomFieldRAM.deterministicCode body) s,draws) (by rw [v];simp)
      obtain ⟨u,path,corr⟩:=bank_step_at (RandomFieldRAM.deterministicCode body) P
        (det_fetch atPC) block pair go clear
      rw [v,path.counted]
      exact coupled_pure ⟨corr,hd⟩
    | uniform a =>
      obtain ⟨start,last⟩ := placed_append block
      let pre:=controlState (doubleAddresses (a,0,0)) t
      have lead : DetPath P t pre 3 := control_run P _ _ _ start pc pair.live
      have ppc : pre.pc=phasePc e s.pc+3 := by simp [pre,controlState,doubleAddresses,NatCommand.apply,pc,Nat.add_assoc]
      have pnat (i : ℕ) : pre.naturals (evenCell i)=s.naturals i := by
        simpa (disch:=omega) [pre,controlState,doubleAddresses,NatCommand.apply,NatCommand.effect,
          evenCell,Function.update_of_ne] using pair.nat i
      have pkeep (i : ℕ) (hi : 3 ≤ i) : pre.naturals (oddCell i)=kn i := by
        simpa (disch:=omega) [pre,controlState,doubleAddresses,NatCommand.apply,NatCommand.effect,
          oddCell,Function.update_of_ne] using pair.keptNat i hi
      have pa : pre.naturals 1=evenCell (s.naturals a) := by
        change t.naturals (evenCell a)+t.naturals (evenCell a)=2*s.naturals a
        rw [show t.naturals (evenCell a)=s.naturals a from pair.nat a];omega
      have pop : P[pre.pc]?=some (.uniform 1) := by
        rw [ppc]; have site : Placed P (phasePc e s.pc+3) [.uniform 1] := last
        simpa using site 0 (by simp)
      rw [show 4=3+1 by decide,continuation_succ_right,lead.counted,PMF.pure_bind,
        random_draw P pre old 1 pair.live pop,random_draw body s draws a go atPC]
      apply coupled_maps
      intro x _
      refine ⟨?_,by omega⟩
      constructor
      · simp [FieldRAM.nextField,FieldRAM.touch,go,ppc,phasePc];omega
      · exact pair.live
      · exact pnat
      · intro i; rw [show pre.naturals 1=evenCell (s.naturals a) from pa]
        exact even_write t.fields s.fields pair.field _ i x
      · exact pkeep
      · intro i
        change Function.update t.fields (pre.naturals 1) x (oddCell i)=kf i
        rw [pa,Function.update_of_ne (by unfold evenCell oddCell;omega),pair.keptField]
      · exact pair.cost
      · simp only [FieldRAM.nextField,FieldRAM.touch,List.foldl_cons,List.foldl_nil,pa]
        change max t.fieldSpace (evenCell (s.naturals a)+1) ≤ max cap (2*max s.fieldSpace (s.naturals a+1))
        have bound : t.fieldSpace≤max cap (2*s.fieldSpace) := pair.space
        unfold evenCell;omega

end ANTLocal.Ch20.Berlekamp.Handoff
