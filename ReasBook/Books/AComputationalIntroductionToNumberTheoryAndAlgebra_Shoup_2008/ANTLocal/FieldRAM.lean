/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Basic
@[expose] public section
namespace ANTLocal.Computation.FieldRAM

/-- Finite programs operate on natural-number control registers and field cells.
Ring arithmetic, inversion of units, and zero tests are the charged primitives.
An attempted inverse of a nonunit faults and cannot produce a successful output. Natural control work,
addressing, and moves are not field operations. This is a field-operation model,
not a claim about bit complexity or RAM running time. -/
inductive Instr where
  | natConst (dst value : ℕ)
  | natAdd (dst lhs rhs : ℕ)
  | natSub (dst lhs rhs : ℕ)
  | natMul (dst lhs rhs : ℕ)
  | natDiv (dst lhs rhs : ℕ)
  | natMod (dst lhs rhs : ℕ)
  | natLoad (dst addr : ℕ)
  | natStore (addr src : ℕ)
  | fieldConst (addr : ℕ) (value : ℤ)
  | fieldMove (dst src : ℕ)
  | fieldAdd (dst lhs rhs : ℕ)
  | fieldSub (dst lhs rhs : ℕ)
  | fieldMul (dst lhs rhs : ℕ)
  | fieldInv (dst src : ℕ)
  | branchNatEq (lhs rhs yes no : ℕ)
  | branchNatLt (lhs rhs yes no : ℕ)
  | branchFieldZero (addr yes no : ℕ)
  | jump (pc : ℕ)
  | halt
  deriving DecidableEq, Repr
abbrev Program := List Instr
inductive Status where
  | running | done | fault
  deriving DecidableEq, Repr
structure Input (F : Type*) where
  naturals : List ℕ
  fields : List F
structure Output (F : Type*) where
  naturals : List ℕ
  fields : List F
structure State (F : Type*) where
  pc : ℕ
  naturals : ℕ → ℕ
  fields : ℕ → F
  status : Status
  fieldOps : ℕ
  fieldSpace : ℕ

def initial {F : Type*} [Zero F] (input : Input F) : State F where
  pc := 0
  naturals := fun i ↦ input.naturals[i]?.getD 0
  fields := fun i ↦ input.fields[i]?.getD 0
  status := .running
  fieldOps := 0
  fieldSpace := input.fields.length

def touch {F : Type*} (s : State F) (addresses : List ℕ) : State F :=
  {s with fieldSpace := addresses.foldl (fun high a ↦ max high (a+1)) s.fieldSpace}

def nextNat {F : Type*} (s : State F) (dst value : ℕ) : State F :=
  {s with pc := s.pc+1, naturals := Function.update s.naturals dst value}

def nextField {F : Type*} (s : State F) (dst : ℕ) (value : F)
    (readAddresses : List ℕ) (charged : ℕ) : State F :=
  touch {s with pc := s.pc+1, fields := Function.update s.fields dst value, fieldOps := s.fieldOps+charged} (dst :: readAddresses)

/-- All field addresses in an instruction are indirect: the indicated natural
register contains the address of the field cell. There is no answer oracle. -/
noncomputable def step {F : Type*} [Ring F] (code : Program) (s : State F) : State F := by
  classical
  exact if s.status ≠ .running then s else
    match code[s.pc]? with
    | none => {s with status := .fault}
    | some (.natConst d v) => nextNat s d v
    | some (.natAdd d a b) => nextNat s d (s.naturals a+s.naturals b)
    | some (.natSub d a b) => nextNat s d (s.naturals a-s.naturals b)
    | some (.natMul d a b) => nextNat s d (s.naturals a*s.naturals b)
    | some (.natDiv d a b) => nextNat s d (s.naturals a/s.naturals b)
    | some (.natMod d a b) => nextNat s d (s.naturals a%s.naturals b)
    | some (.natLoad d a) => nextNat s d (s.naturals (s.naturals a))
    | some (.natStore a v) => nextNat s (s.naturals a) (s.naturals v)
    | some (.fieldConst a v) => nextField s (s.naturals a) (v : F) [] 0
    | some (.fieldMove d a) => nextField s (s.naturals d) (s.fields (s.naturals a)) [s.naturals a] 0
    | some (.fieldAdd d a b) => nextField s (s.naturals d)
        (s.fields (s.naturals a)+s.fields (s.naturals b)) [s.naturals a,s.naturals b] 1
    | some (.fieldSub d a b) => nextField s (s.naturals d)
        (s.fields (s.naturals a)-s.fields (s.naturals b)) [s.naturals a,s.naturals b] 1
    | some (.fieldMul d a b) => nextField s (s.naturals d)
        (s.fields (s.naturals a)*s.fields (s.naturals b)) [s.naturals a,s.naturals b] 1
    | some (.fieldInv d a) =>
        if h : IsUnit (s.fields (s.naturals a)) then
          nextField s (s.naturals d) ((h.unit⁻¹ : Fˣ) : F) [s.naturals a] 1
        else {s with status := .fault}
    | some (.branchNatEq a b y n) => {s with pc := if s.naturals a=s.naturals b then y else n}
    | some (.branchNatLt a b y n) => {s with pc := if s.naturals a<s.naturals b then y else n}
    | some (.branchFieldZero a y n) =>
        touch {s with pc := (if s.fields (s.naturals a)=0 then y else n), fieldOps := s.fieldOps+1} [s.naturals a]
    | some (.jump p) => {s with pc := p}
    | some .halt => {s with status := .done, fieldSpace := max s.fieldSpace (s.naturals 1)}

noncomputable def run {F : Type*} [Ring F] (code : Program) (input : Input F) : ℕ → State F
  | 0 => initial input
  | n+1 => step code (run code input n)

/-- Output protocol: natural registers0/1 give natural/field output lengths;
natural output is read at registers2,... and field output at cells0,.... -/
def readOutput {F : Type*} (s : State F) : Output F where
  naturals := List.ofFn (fun i : Fin (s.naturals 0) ↦ s.naturals (i.val+2))
  fields := List.ofFn (fun i : Fin (s.naturals 1) ↦ s.fields i.val)

def Executes {F : Type*} [Ring F] (code : Program) (input : Input F)
    (output : Output F) (fuel fieldOps fieldSpace : ℕ) : Prop :=
  let s := run code input fuel
  s.status = .done ∧ readOutput s = output ∧
    s.fieldOps = fieldOps ∧ s.fieldSpace = fieldSpace

/-- A convenient bounded execution assertion. The charges and space must arise
from an actual finite run; neither is a user-supplied annotation on an answer. -/
def ComputesWithin {F : Type*} [Ring F] (code : Program) (input : Input F)
    (output : Output F) (opBound spaceBound : ℕ) : Prop :=
  ∃ fuel ops space, Executes code input output fuel ops space ∧
    ops ≤ opBound ∧ space ≤ spaceBound

/-- Workspace excludes the already supplied dense input cells. Those cells may
be reused in place; fieldSpace remains the actual highest touched address+1.
Use this predicate only when the source measures auxiliary storage. -/
def ComputesWithWorkspace {F : Type*} [Ring F] (code : Program) (input : Input F)
    (output : Output F) (opBound workspaceBound : ℕ) : Prop :=
  ComputesWithin code input output opBound (input.fields.length + workspaceBound)

end ANTLocal.Computation.FieldRAM
