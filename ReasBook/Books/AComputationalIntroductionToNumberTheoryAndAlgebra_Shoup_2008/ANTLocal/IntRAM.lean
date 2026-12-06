/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# A deterministic integer RAM for source algorithm-existence Statements

The instruction language is the textbook's finite integer RAM (§3.2): integer
addition, subtraction, multiplication, floor division; comparisons and branching;
direct/indirect addressing; halt. A branch preserves the whole memory. Invalid
negative indirect addresses and division by zero cannot step. Every executed
instruction takes one unit, and every intermediate memory cell is polynomially
bounded in the input-cell count plus elapsed instructions, as required in §3.2.

Input/output integers are serialized as a sign bit, a digit-count header, and
little-endian binary digits. The whole integer is never provided in a single
input cell. Output is the same encoded prefix; work cells beyond it are allowed.
`ComputesWithin` connects a time bound to an actual finite execution and output.
It is not a free cost field and has no correctness or complexity assumptions.
-/

@[expose] public section

namespace ANTLocal.IntRAM

abbrev Memory := ℕ → ℤ

inductive Operand where
  | constant (value : ℤ)
  | direct (address : ℕ)
  | indirect (pointer : ℕ)
  deriving DecidableEq

inductive Destination where
  | direct (address : ℕ)
  | indirect (pointer : ℕ)
  deriving DecidableEq

inductive Arithmetic where
  | add | sub | mul | div
  deriving DecidableEq

inductive Comparison where
  | eq | ne | lt | gt | le | ge
  deriving DecidableEq

inductive Instruction where
  | arithmetic (op : Arithmetic) (left right : Operand) (destination : Destination)
  | branch (op : Comparison) (left right : Operand) (target : ℕ)
  | halt
  deriving DecidableEq

abbrev Program := List Instruction

structure State where
  pc : ℕ
  memory : Memory

def read (memory : Memory) : Operand → Option ℤ
  | .constant value => some value
  | .direct address => some (memory address)
  | .indirect pointer =>
      if 0 ≤ memory pointer then some (memory (memory pointer).toNat) else none

def address (memory : Memory) : Destination → Option ℕ
  | .direct index => some index
  | .indirect pointer =>
      if 0 ≤ memory pointer then some (memory pointer).toNat else none

def arithmetic (op : Arithmetic) (a b : ℤ) : Option ℤ :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .div => if b = 0 then none else some (Int.fdiv a b)

def comparison (op : Comparison) (a b : ℤ) : Bool :=
  match op with
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)
  | .lt => decide (a < b)
  | .gt => decide (a > b)
  | .le => decide (a ≤ b)
  | .ge => decide (a ≥ b)

/-- One deterministic executed instruction. HALT has no outgoing step. -/
def step (program : Program) (state : State) : Option State :=
  match program.getD state.pc .halt with
  | .halt => none
  | .arithmetic op left right destination => do
      let a ← read state.memory left
      let b ← read state.memory right
      let value ← arithmetic op a b
      let index ← address state.memory destination
      return ⟨state.pc + 1, Function.update state.memory index value⟩
  | .branch op left right target => do
      let a ← read state.memory left
      let b ← read state.memory right
      return ⟨if comparison op a b then target else state.pc + 1, state.memory⟩

/-- The actual state after exactly fuel executed instructions. -/
def run (program : Program) (initial : State) : ℕ → Option State
  | 0 => some initial
  | fuel + 1 => (run program initial fuel).bind (step program)

def binaryDigits (n : ℕ) : List ℕ :=
  if n = 0 then [0] else Nat.digits 2 n

/-- This agrees with the book's len(0)=1 convention. -/
def bitLength (n : ℤ) : ℕ := max 1 n.natAbs.size

def serializeInteger (n : ℤ) : List ℤ :=
  (if n < 0 then 1 else 0) :: ((binaryDigits n.natAbs).length : ℤ) ::
    (binaryDigits n.natAbs).map Int.ofNat

/-- Count header followed by sign/length/digits for each integer. -/
def serialize (input : List ℤ) : List ℤ :=
  (input.length : ℤ) :: input.flatMap serializeInteger

def inputMemory (input : List ℤ) : Memory :=
  fun i ↦ (serialize input).getD i 0

def outputMatches (memory : Memory) (output : List ℤ) : Prop :=
  ∀ i : ℕ, i < (serialize output).length → memory i = (serialize output).getD i 0

/-- An actual halting run (including one final instruction for HALT) with the required encoded output and a uniform bound
on every memory cell at every intermediate time. C and d are program constants. -/
def Executes (program : Program) (input output : List ℤ) (time C d : ℕ) : Prop :=
  ∃ fuel : ℕ, ∃ finalState : State, time = fuel + 1 ∧
    run program ⟨0, inputMemory input⟩ fuel = some finalState ∧
    program.getD finalState.pc .halt = .halt ∧
    outputMatches finalState.memory output ∧
    (∀ elapsed : ℕ, elapsed ≤ fuel → ∀ state : State,
      run program ⟨0, inputMemory input⟩ elapsed = some state →
      ∀ cell : ℕ, (state.memory cell).natAbs ≤
        C * ((serialize input).length + elapsed + 1) ^ d)

/-- A real-valued time bound applied to the actual integer instruction count. -/
def ComputesWithin (program : Program) (input output : List ℤ) (bound : ℝ) (C d : ℕ) : Prop :=
  ∃ time : ℕ, (time : ℝ) ≤ bound ∧ Executes program input output time C d

/-- The source's well-behaved cost condition, on positive arguments only. -/
def WellBehaved (M : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < n → 0 < M n) ∧
    ∃ γ : ℝ, 1 ≤ γ ∧ ∀ a b : ℕ, 0 < a → 0 < b →
      M a + M b ≤ M (a + b) ∧ M (a + b) ≤ γ * (M a + M b)

/-- The hypothesis in §3.5 that integer multiplication is available in at most
M(ell) time; this requires actual executions, not a declared arithmetic budget. -/
def MultiplicationTimeBound (M : ℕ → ℝ) : Prop :=
  ∃ program : Program, ∃ C d : ℕ, 0 < C ∧
    ∀ ell : ℕ, 0 < ell → ∀ a b : ℤ,
      bitLength a ≤ ell → bitLength b ≤ ell →
        ComputesWithin program [a, b] [a * b] (M ell) C d

/-- Actual raw-array input/output execution, for source algorithms whose inputs
are already digit arrays, polynomial arrays, or floating-point exponent words.
The input array is stored verbatim; no conversion is performed before the run. -/
def ExecutesRaw (program : Program) (input outputPrefix : List ℤ) (time C d : ℕ) : Prop :=
  ∃ fuel : ℕ, ∃ finalState : State, time = fuel + 1 ∧
    run program ⟨0, fun i ↦ input.getD i 0⟩ fuel = some finalState ∧
    program.getD finalState.pc .halt = .halt ∧
    (∀ i : ℕ, i < outputPrefix.length → finalState.memory i = outputPrefix.getD i 0) ∧
    (∀ elapsed : ℕ, elapsed ≤ fuel → ∀ state : State,
      run program ⟨0, fun i ↦ input.getD i 0⟩ elapsed = some state →
      ∀ cell : ℕ, (state.memory cell).natAbs ≤ C * (input.length + elapsed + 1) ^ d)

def ComputesRawWithin (program : Program) (input outputPrefix : List ℤ)
    (bound : ℝ) (C d : ℕ) : Prop :=
  ∃ time : ℕ, (time : ℝ) ≤ bound ∧ ExecutesRaw program input outputPrefix time C d

/-- One base-b digit vector, with its word-sized length header. -/
def radixVector (base n : ℕ) : List ℤ :=
  let digits := if n = 0 then [0] else Nat.digits base n
  (digits.length : ℤ) :: digits.map Int.ofNat

/-- Kernel-checked signed division boundary cases distinguish floor division
from Lean's Euclidean `/` at a negative denominator. -/
theorem signed_division_boundary_cases :
    arithmetic .div 7 (-2) = some (-4) ∧
    arithmetic .div (-7) 2 = some (-4) ∧ arithmetic .div 1 0 = none := by decide

/-- Branches never alter the store. -/
theorem branch_preserves_memory (program : Program) (state next : State)
    (op : Comparison) (left right : Operand) (target : ℕ)
    (h : program.getD state.pc .halt = .branch op left right target)
    (hstep : step program state = some next) : next.memory = state.memory := by sorry

/-- A program and initial state determine at most one state after each time. -/
theorem run_deterministic (program : Program) (initial s t : State) (time : ℕ)
    (hs : run program initial time = some s) (ht : run program initial time = some t) : s = t := by
  exact Option.some.inj (hs.symm.trans ht)

end ANTLocal.IntRAM

end
