/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine
abbrev evenCell (i : ℕ) := 2*i
abbrev oddCell (i : ℕ) := 2*i+1
abbrev phasePc (entry pc : ℕ) := entry+4*pc

def addressRegs : Instr → ℕ × ℕ × ℕ
  | .natLoad _ a | .natStore a _ | .fieldConst a _ | .branchFieldZero a _ _ => (a,0,0)
  | .fieldMove d a | .fieldInv d a => (d,a,0)
  | .fieldAdd d a b | .fieldSub d a b | .fieldMul d a b => (d,a,b)
  | _ => (0,0,0)

def doubleAddresses (regs : ℕ × ℕ × ℕ) : List NatCommand :=
  [.add 1 (evenCell regs.1) (evenCell regs.1),.add 3 (evenCell regs.2.1) (evenCell regs.2.1),
   .add 5 (evenCell regs.2.2) (evenCell regs.2.2)]

def bankOp (entry resume : ℕ) : Instr → Instr
  | .natConst d v => .natConst (evenCell d) v
  | .natAdd d l r => .natAdd (evenCell d) (evenCell l) (evenCell r)
  | .natSub d l r => .natSub (evenCell d) (evenCell l) (evenCell r)
  | .natMul d l r => .natMul (evenCell d) (evenCell l) (evenCell r)
  | .natDiv d l r => .natDiv (evenCell d) (evenCell l) (evenCell r)
  | .natMod d l r => .natMod (evenCell d) (evenCell l) (evenCell r)
  | .natLoad d _ => .natLoad (evenCell d) 1
  | .natStore _ a => .natStore 1 (evenCell a)
  | .fieldConst _ v => .fieldConst 1 v
  | .fieldMove _ _ => .fieldMove 1 3
  | .fieldAdd _ _ _ => .fieldAdd 1 3 5
  | .fieldSub _ _ _ => .fieldSub 1 3 5
  | .fieldMul _ _ _ => .fieldMul 1 3 5
  | .fieldInv _ _ => .fieldInv 1 3
  | .branchNatEq l r y n => .branchNatEq (evenCell l) (evenCell r) (phasePc entry y) (phasePc entry n)
  | .branchNatLt l r y n => .branchNatLt (evenCell l) (evenCell r) (phasePc entry y) (phasePc entry n)
  | .branchFieldZero _ y n => .branchFieldZero 1 (phasePc entry y) (phasePc entry n)
  | .jump p => .jump (phasePc entry p)
  | .halt => .jump resume

def bankBlock (entry resume : ℕ) (op : Instr) : Program :=
  controlCode (doubleAddresses (addressRegs op)) ++ [det (bankOp entry resume op)]
def bankCode (entry resume : ℕ) (code : FieldRAM.Program) : Program :=
  code.flatMap (bankBlock entry resume)

@[simp] theorem bankBlock_length (e k : ℕ) (op : Instr) : (bankBlock e k op).length=4 := by rfl
@[simp] theorem bankCode_length (e k : ℕ) (code : FieldRAM.Program) : (bankCode e k code).length=4*code.length := by
  induction code with
  | nil => simp [bankCode]
  | cons op tail ih => change (bankBlock e k op ++ bankCode e k tail).length=_
                       simp [ih,Nat.mul_add,Nat.add_comm]

private theorem bank_fetch {P : Program} {entry resume : ℕ} (body : FieldRAM.Program)
    (loc : Placed P entry (bankCode entry resume body)) {i : ℕ} {op : Instr}
    (fetch : body[i]?=some op) : Placed P (phasePc entry i) (bankBlock entry resume op) := by
  suffices aux : ∀ (cs : FieldRAM.Program) (j start : ℕ), cs[j]?=some op →
      Placed P start (bankCode entry resume cs) → Placed P (start+4*j) (bankBlock entry resume op) from
    aux body i entry fetch loc
  intro cs
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    intro j start found all
    change Placed P start (bankBlock entry resume hd ++ bankCode entry resume tl) at all
    obtain ⟨head,tail⟩ := placed_append all
    cases j with
    | zero => simp at found
              subst hd
              simpa using head
    | succ j =>
      have r := ih j (start+4) (by simpa using found) (by simpa using tail)
      convert r using 1 <;> omega

/-- The virtual RAM uses even cells. Private input and metadata live on the
odd bank and are untouched by every virtual instruction, including indirect stores. -/
structure Banked {F : Type*} (entry resume cap : ℕ) (keepNat : ℕ → ℕ) (keepField : ℕ → F)
    (s real : State F) : Prop where
  pc : real.pc = if s.status=.done then resume else phasePc entry s.pc
  live : real.status=.running
  nat : ∀ i, real.naturals (evenCell i)=s.naturals i
  field : ∀ i, real.fields (evenCell i)=s.fields i
  keptNat : ∀ i, 3 ≤ i → real.naturals (oddCell i)=keepNat i
  keptField : ∀ i, real.fields (oddCell i)=keepField i
  cost : real.fieldOps=s.fieldOps
  space : real.fieldSpace ≤ max cap (2*s.fieldSpace)

private structure Prepared {F : Type*} (regs : ℕ × ℕ × ℕ) (s a : State F) : Prop where
  pc : a.pc=s.pc+3
  nat : ∀ i, a.naturals (evenCell i)=s.naturals (evenCell i)
  keep : ∀ i, 3 ≤ i → a.naturals (oddCell i)=s.naturals (oddCell i)
  x : a.naturals 1=evenCell (s.naturals (evenCell regs.1))
  y : a.naturals 3=evenCell (s.naturals (evenCell regs.2.1))
  z : a.naturals 5=evenCell (s.naturals (evenCell regs.2.2))
  fields : a.fields=s.fields
  live : a.status=s.status
  cost : a.fieldOps=s.fieldOps
  space : a.fieldSpace=s.fieldSpace

private theorem prepared {F : Type*} (r : ℕ × ℕ × ℕ) (s : State F) :
    Prepared r s (controlState (doubleAddresses r) s) := by
  constructor <;> intros <;> simp (disch := omega) [controlState,doubleAddresses,
    NatCommand.apply,NatCommand.effect,evenCell,oddCell,Function.update_of_ne] <;> omega

private theorem update_even {α : Type*} (real virt : ℕ → α) (read : ∀ i, real (evenCell i)=virt i)
    (k : ℕ) (v : α) (i : ℕ) :
    Function.update real (evenCell k) v (evenCell i)=Function.update virt k v i := by
  by_cases h : i=k
  · subst i; simp
  · have h' : evenCell i ≠ evenCell k := by unfold evenCell;omega
    simp [Function.update_of_ne,h,h',read]

private theorem update_odd {α : Type*} (m : ℕ → α) (k : ℕ) (v : α) (i : ℕ) :
    Function.update m (evenCell k) v (oddCell i)=m (oddCell i) := by
  apply Function.update_of_ne
  unfold oddCell evenCell
  omega

set_option maxHeartbeats 5000000 in
theorem bank_step_at {F : Type*} [Field F] (body : FieldRAM.Program) (P : Program)
    {entry resume cap : ℕ} {kn : ℕ → ℕ} {kf : ℕ → F} {s t : State F}
    {op : Instr} (found : body[s.pc]?=some op)
    (site : Placed P (phasePc entry s.pc) (bankBlock entry resume op)) (enc : Banked entry resume cap kn kf s t)
    (run : s.status=.running) (ok : (FieldRAM.step body s).status ≠ .fault) :
    ∃ u, DetPath P t u 4 ∧ Banked entry resume cap kn kf (FieldRAM.step body s) u := by
  classical
  obtain ⟨pre,last⟩ := placed_append site
  let regs := addressRegs op
  let a := controlState (doubleAddresses regs) t
  have tick : DetPath P t a 3 := control_run P _ _ _ pre (by simpa [run] using enc.pc) enc.live
  obtain ⟨pc,nat,keep,x,y,z,fields,live,cost,space⟩ := prepared regs t
  change a.pc=t.pc+3 at pc
  have ap : a.pc=phasePc entry s.pc+3 := by rw [pc];simp [enc.pc,run]
  have av : a.status=.running := live.trans enc.live
  have an (i : ℕ) : a.naturals (evenCell i)=s.naturals i := (nat i).trans (enc.nat i)
  have af (i : ℕ) : a.fields (evenCell i)=s.fields i := by rw [show a.fields=t.fields from fields,enc.field]
  have ak (i : ℕ) (hi : 3 ≤ i) : a.naturals (oddCell i)=kn i := (keep i hi).trans (enc.keptNat i hi)
  have ao (i : ℕ) : a.fields (oddCell i)=kf i := by rw [show a.fields=t.fields from fields,enc.keptField]
  have ac : a.fieldOps=s.fieldOps := cost.trans enc.cost
  have ax : a.naturals 1=evenCell (s.naturals (addressRegs op).1) := x.trans (congrArg _ (enc.nat _))
  have ay : a.naturals 3=evenCell (s.naturals (addressRegs op).2.1) := y.trans (congrArg _ (enc.nat _))
  have az : a.naturals 5=evenCell (s.naturals (addressRegs op).2.2) := z.trans (congrArg _ (enc.nat _))
  have ar : a.fieldSpace ≤ max cap (2*s.fieldSpace) := space.trans_le enc.space
  have hits : P[a.pc]?=some (det (bankOp entry resume op)) := by
    have h := last 0 (by simp)
    simpa only [ap, List.getElem?_cons_zero, Nat.add_zero,controlCode,doubleAddresses,
      List.map_cons,List.map_nil, List.length_cons,List.length_nil,Nat.reduceAdd] using h
  let realCode := RandomFieldRAM.deterministicCode P
  refine ⟨FieldRAM.step realCode a,tick.trans (DetPath.one hits rfl),?_⟩
  have actual : realCode[a.pc]?=some (bankOp entry resume op) := det_fetch hits
  clear pre last tick hits pc nat keep x y z fields live cost space
  cases op <;>
    simp only [addressRegs] at ax ay az <;>
    simp only [FieldRAM.step,run,ne_eq,not_true_eq_false,if_false,found,actual,av,bankOp] at ok ⊢
  all_goals try split at ok <;> try contradiction
  all_goals try split <;> rename_i invCase
  all_goals try simp_all only [af,ax,ay,az,not_true_eq_false]
  all_goals constructor
  all_goals intros
  all_goals simp (config := { failIfUnchanged := false }) only [FieldRAM.nextNat,FieldRAM.nextField,
    FieldRAM.touch,List.foldl_cons,List.foldl_nil,av,run,an,af,ak,ao,ac,ax,ay,az,
    update_even _ _ an,update_even _ _ af,update_odd,ap,FieldRAM.Status.noConfusion,if_false,if_true]
  all_goals first | assumption | rfl | (simp_all [phasePc,evenCell] <;> try omega)
  all_goals first | apply update_even _ _ af | exact (update_odd _ _ _ _).trans (ao _)


set_option maxHeartbeats 5000000 in
theorem bank_step {F : Type*} [Field F] (body : FieldRAM.Program) (P : Program)
    {entry resume cap : ℕ} {kn : ℕ → ℕ} {kf : ℕ → F} {s t : State F}
    (loc : Placed P entry (bankCode entry resume body)) (enc : Banked entry resume cap kn kf s t)
    (run : s.status=.running) (ok : (FieldRAM.step body s).status ≠ .fault) :
    ∃ u, DetPath P t u 4 ∧ Banked entry resume cap kn kf (FieldRAM.step body s) u := by
  classical
  obtain ⟨op,found⟩ : ∃ op, body[s.pc]?=some op := by
    cases h : body[s.pc]? with
    | none => simp [FieldRAM.step,run,h] at ok
    | some op => exact ⟨op,rfl⟩
  exact bank_step_at body P found (bank_fetch body loc found) enc run ok

/-- Execute a whole successful deterministic subprogram. A virtual halt
branches to the caller, leaving the physical machine running. -/
theorem bank_run {F : Type*} [Field F] (body : FieldRAM.Program) (P : Program)
    (input : FieldRAM.Input F) {entry resume cap : ℕ} {kn : ℕ → ℕ} {kf : ℕ → F}
    (t : State F) (loc : Placed P entry (bankCode entry resume body))
    (init : Banked entry resume cap kn kf (FieldRAM.initial input) t) (fuel : ℕ)
    (safe : (FieldRAM.run body input fuel).status ≠ .fault) :
    ∃ n u, DetPath P t u n ∧ Banked entry resume cap kn kf (FieldRAM.run body input fuel) u := by
  induction fuel with
  | zero => exact ⟨0,t,.nil _,init⟩
  | succ n ih =>
    let s := FieldRAM.run body input n
    change (FieldRAM.step body s).status ≠ .fault at safe
    have clean : s.status≠.fault := by
      intro bad
      simp [FieldRAM.step,bad] at safe
    obtain ⟨clock,u,ran,corr⟩ := ih clean
    change Banked entry resume cap kn kf s u at corr
    by_cases live : s.status=.running
    · obtain ⟨z,last,ok⟩ := bank_step body P loc corr live safe
      exact ⟨_,z,ran.trans last,ok⟩
    · exact ⟨clock,u,ran,by simpa [FieldRAM.run,FieldRAM.step,show (FieldRAM.run body input n).status≠.running from live] using corr⟩

end ANTLocal.Ch20.Berlekamp.Handoff
end
