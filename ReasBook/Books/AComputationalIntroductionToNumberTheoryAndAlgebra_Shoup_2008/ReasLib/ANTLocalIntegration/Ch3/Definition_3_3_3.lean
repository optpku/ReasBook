/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_3_3_Arithmetic

/-!
# Definition 3.3.3: arithmetic instructions in the RAM

The source's arithmetic instructions are of the form `γ ← α ⋆ β`, where `⋆` is one of addition,
subtraction, multiplication, or integer division `⌊·/·⌋`, the operands `α`, `β` have one of the
shapes `c`, `m[a]`, `m[m[a]]` (`c : ℤ`, `a : ℕ`), the destination `γ` has one of the shapes `m[a]`
or `m[m[a]]`, and execution evaluates `α ⋆ β` and stores it in `γ`.

The instruction shape, its operands, and its operations are owned by `Machine.Instr.arithmetic`,
`Machine.Operand`, and `Machine.ArithOp`; the observable outcome of executing one is the reusable
pair `Machine.ArithResult` of written address and stored value. This file is the thin source-facing
entry stating the execution semantics and the four operation values.
-/

public section

namespace Machine

/-- Definition 3.3.3 (1): executing the arithmetic instruction `γ ← α ⋆ β` evaluates `α ⋆ β` and
stores it in the destination `γ`. The written address is `(ArithResult s op α β a indirect).1` (the
direct cell `m[a]` or the indirect cell `m[m[a]]`) and the stored value is
`(ArithResult s op α β a indirect).2`; the resulting memory state is
`Function.update s γ (α ⋆ β)`. -/
theorem definition_3_3_3_arithmetic (s : ℕ → ℤ) (op : ArithOp) (α β : Operand) (a : ℕ)
    (indirect : Bool) :
    (ArithResult s op α β a indirect).2 =
        RAM.ArithOp.eval op (RAM.Operand.eval s α) (RAM.Operand.eval s β) ∧
      (ArithResult s op α β a indirect).1 = RAM.destAddr s a indirect :=
  sorry

/-- Definition 3.3.3 (2): the operation `⋆` of an arithmetic instruction is one of addition,
subtraction, multiplication, or integer division, and on operand values it is `x + y`, `x - y`,
`x * y`, and `x / y` (floor division `⌊x / y⌋`), respectively. -/
theorem definition_3_3_3_operation (x y : ℤ) :
    RAM.ArithOp.eval ArithOp.add x y = x + y ∧ RAM.ArithOp.eval ArithOp.sub x y = x - y ∧
      RAM.ArithOp.eval ArithOp.mul x y = x * y ∧ RAM.ArithOp.eval ArithOp.div x y = Int.fdiv x y :=
  sorry

end Machine

-- Canonical anchors: the already-owned instruction, operand, and operation types, the source's
-- execution outcome `ArithResult` with its access lemmas, and the step relation of the RAM.
open Machine in
#check @Instr.arithmetic
open Machine in
#check @Operand
open Machine in
#check @ArithOp
open Machine in
#check ArithResult
open Machine in
#check ArithResult.eval
open Machine in
#check ArithResult.store
open Machine in
#check ArithResult.write_spec
open Machine in
#check ArithResult.write_of_ne
open Machine in
#check RAM.Operand.eval
open Machine in
#check RAM.ArithOp.eval
open Machine in
#check RAM.destAddr
open Machine in
#check RAM.Step

end
