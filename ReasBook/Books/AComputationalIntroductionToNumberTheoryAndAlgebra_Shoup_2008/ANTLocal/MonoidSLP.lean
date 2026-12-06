/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.Basic

/-! # Straight-line monoid programs with actual squaring/multiplication counts.
Every instruction appends one register. Squares and general multiplications are
separate syntactic operations; constants are free. WellFormed forbids forward or
out-of-range register reads. There are no oracle values or cost fields. -/

@[expose] public section

namespace ANTLocal.MonoidSLP

inductive Instruction where
  | one
  | square (source : ℕ)
  | mul (left right : ℕ)
  deriving DecidableEq

structure Circuit where
  code : List Instruction
  outputs : List ℕ

def instructionValid (registers : ℕ) : Instruction → Prop
  | .one => True
  | .square i => i < registers
  | .mul i j => i < registers ∧ j < registers

def codeValid : ℕ → List Instruction → Prop
  | _, [] => True
  | count, instruction :: tail => instructionValid count instruction ∧ codeValid (count + 1) tail

def Circuit.WellFormed (circuit : Circuit) (inputs : ℕ) : Prop :=
  codeValid inputs circuit.code ∧ ∀ i ∈ circuit.outputs, i < inputs + circuit.code.length

def instructionValue {G : Type*} [Monoid G] (values : List G) : Instruction → G
  | .one => 1
  | .square i => values.getD i 1 * values.getD i 1
  | .mul i j => values.getD i 1 * values.getD j 1

def run {G : Type*} [Monoid G] : List G → List Instruction → List G
  | values, [] => values
  | values, instruction :: tail => run (values ++ [instructionValue values instruction]) tail

def Circuit.eval {G : Type*} [Monoid G] (circuit : Circuit) (inputs : List G) : List G :=
  circuit.outputs.map (fun i ↦ (run inputs circuit.code).getD i 1)

def Circuit.squarings (circuit : Circuit) : ℕ :=
  circuit.code.countP (fun instruction ↦ match instruction with | .square _ => true | _ => false)

def Circuit.multiplications (circuit : Circuit) : ℕ :=
  circuit.code.countP (fun instruction ↦ match instruction with | .mul _ _ => true | _ => false)

end ANTLocal.MonoidSLP

end
