/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM

/-!
# Executing an arithmetic instruction `γ ← α ⋆ β` (Definition 3.3.3)

The source's arithmetic instruction `γ ← α ⋆ β` evaluates `α ⋆ β` and stores the value in the
destination `γ`. Both the operand shapes (`c`, `m[a]`, `m[m[a]]`) and the four operations
(addition, subtraction, multiplication, integer division `⌊·/·⌋`) are already owned by
`Machine.Operand` and `Machine.ArithOp`, and the source's *evaluation* is the existing
`Machine.RAM.ArithOp.eval`. What is new is the observable outcome of executing such an instruction:
the address written and the value stored. This module owns that outcome as the pair
`Machine.ArithResult`, together with its access lemmas, so that later §3.3–§3.7 statements about
arithmetic instructions need not unfold `Machine.RAM.Step`.
-/

public section

namespace Machine

/-- The address written by the destination `γ = m[a]` or `m[m[a]]` and the value `α ⋆ β` stored
there, for the arithmetic instruction with operation `op`, operands `α`, `β`, and destination
payload `(a, indirect)`, executed in the memory state `s : ℕ → ℤ`. The first component is the
written address `Machine.RAM.destAddr` and the second the value `Machine.RAM.ArithOp.eval` of the
operation on the operand values. -/
noncomputable def ArithResult (s : ℕ → ℤ) (op : ArithOp) (α β : Operand) (a : ℕ)
    (indirect : Bool) : ℕ × ℤ :=
  (RAM.destAddr s a indirect, RAM.ArithOp.eval op (RAM.Operand.eval s α) (RAM.Operand.eval s β))

namespace ArithResult

/-- The value stored by the arithmetic instruction is the value `α ⋆ β` of
`Machine.RAM.ArithOp.eval` applied to the operand values `Machine.Operand.eval s α` and
`Machine.Operand.eval s β`. -/
theorem eval (s : ℕ → ℤ) (op : ArithOp) (α β : Operand) (a : ℕ) (indirect : Bool) :
    (ArithResult s op α β a indirect).2 =
      RAM.ArithOp.eval op (RAM.Operand.eval s α) (RAM.Operand.eval s β) :=
  sorry

/-- The destination written by the arithmetic instruction is the address of `γ`, namely `a` for
`m[a]` and the address held in `m[a]` for `m[m[a]]` (`Machine.RAM.destAddr`). -/
theorem store (s : ℕ → ℤ) (op : ArithOp) (α β : Operand) (a : ℕ) (indirect : Bool) :
    (ArithResult s op α β a indirect).1 = RAM.destAddr s a indirect :=
  sorry

/-- A direct destination `m[a]` writes address `a`, while an indirect destination `m[m[a]]` writes
the non-negative inner value `(s a).toNat` of `m[a]`. -/
theorem write_spec (s : ℕ → ℤ) (op : ArithOp) (α β : Operand) (a : ℕ) (indirect : Bool) :
    (ArithResult s op α β a indirect).1 =
      if indirect then (s a).toNat else a :=
  sorry

/-- Executing the arithmetic instruction only writes the destination `γ`: every cell `c ≠ γ` keeps
its previous value in the updated memory state `Function.update s γ (α ⋆ β)`. -/
theorem write_of_ne (s : ℕ → ℤ) (op : ArithOp) (α β : Operand) (a : ℕ) (indirect : Bool) :
    ∀ c : ℕ, c ≠ (ArithResult s op α β a indirect).1 →
      Function.update s (ArithResult s op α β a indirect).1
        (ArithResult s op α β a indirect).2 c = s c :=
  sorry

end ArithResult

end Machine

end
