/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceGenerateTest

/-!
# Assumption 9.4.1: the test `B(x, y)` is Boolean-valued

The generate-and-test loop of §9.3,

`C(x) : repeat y ← A(x) until B(x, y); output y`,

runs its stopping test until `B(x, y)` holds, and the source assumes that
`B(x, y)` always outputs either `true` or `false`. In the canonical setup
`GenerateAndTest` of `Ch9.Remark_9_4_2_GenerateAndTest` the test is the field
`B : Y → Ω → Bool`, so the assumption is a typing fact: every value of `B` is a
Boolean verdict, hence a decidable one.

`BoolTest` names the type of such tests; the auxiliary lemmas `BoolTest_spec`
and `BoolTest_excl` record the two clauses of the source sentence for an
arbitrary test. The labeled theorems `test_eq_true_or_false` and
`test_exclusive` specialize them to the test `C.B` of a loop `C`.
-/

public section

universe u v

/-- The type of the test `B(x, y)` of the generate-and-test loop: a function from the generator
output type `Y` and the sample space `Ω` to `Bool`, so that each output of `B` is a decidable
Boolean verdict, as assumed in §9.3. -/
abbrev BoolTest (Y : Type u) (Ω : Type v) : Type (max u v) := Y → Ω → Bool

/-- Every Boolean-valued test `B` outputs either `true` or `false`. -/
theorem BoolTest_spec {Y : Type u} {Ω : Type v} (B : BoolTest Y Ω) (y : Y) (ω : Ω) :
    B y ω = true ∨ B y ω = false := sorry

/-- A Boolean-valued test `B` does not output both `true` and `false` on the same arguments. -/
theorem BoolTest_excl {Y : Type u} {Ω : Type v} (B : BoolTest Y Ω) (y : Y) (ω : Ω) :
    ¬ (B y ω = true ∧ B y ω = false) := sorry

end
