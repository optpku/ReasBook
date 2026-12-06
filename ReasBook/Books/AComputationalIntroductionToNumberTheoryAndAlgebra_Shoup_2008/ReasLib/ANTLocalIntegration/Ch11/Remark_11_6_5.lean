/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_6_Reducibility
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Remark 11.6.5: deterministic poly-time reducibility

This file is the source-facing entry for the reducibility sentence in §11.3 of the source, stated
immediately before the source's deterministic poly-time equivalence sentence (which is owned by
`Ch11/Remark_11_6_6.lean`):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 354.




The reusable owner of the notion — the data-bearing reduction witness `Ch11.Reduction` (the
deterministic algorithm `R`, stored as a solver against a `B`-subroutine oracle, with its own step
count and a polynomial overhead bound excluding the subroutine's time) and the `Prop`-valued
relation `Ch11.DeterministicPolyTimeReducible` — already lives in the directly importable foundation
module `Ch11.Remark_11_6_6_Reducibility`. This item introduces no new owner; it recovers the source
sentence as a thin labeled bridge, its unfolding, and the literal source reading of its clauses:
the concrete algorithm `R` (`Ch11.Reduction`, already unpacked by the unfolding above), its
correctness against a `B`-subroutine, the polynomial overhead, and the bound on `R`'s own running
time excluding the subroutine's time.
-/

public section

namespace Ch11

universe u v

/-- Remark 11.6.5 (1): problem `A` is *deterministic poly-time reducible* to problem `B` if there
exists a deterministic algorithm `R` for solving `A` that makes calls to a subroutine for `B`, where
the running time of `R` (not including the running time for the subroutine for `B`) is polynomial in
the input length. `A` and `B` are the source's problems, given as decision predicates on their
instance types, and `len : α → ℕ` is the source's input length; the relation is the chapter owner
`Ch11.DeterministicPolyTimeReducible`, whose witness is a concrete `Ch11.Reduction`. -/
def remark_11_6_5_deterministicPolyTimeReducible {α : Type u} {β : Type v} (A : α → Prop)
    (B : β → Prop) (len : α → ℕ) : Prop :=
  DeterministicPolyTimeReducible A B len

/-- Remark 11.6.5 (1): unfolding of `remark_11_6_5_deterministicPolyTimeReducible` into the
chapter owner: a source reduction exists exactly when some deterministic algorithm
`R : Ch11.Reduction A B len` does, carrying `R`'s correctness against a `B`-subroutine, its step
count, and its polynomial overhead bound excluding the subroutine's running time. -/
theorem remark_11_6_5_deterministicPolyTimeReducible_iff {α : Type u} {β : Type v}
    (A : α → Prop) (B : β → Prop) (len : α → ℕ) :
    remark_11_6_5_deterministicPolyTimeReducible A B len ↔ Nonempty (Reduction A B len) :=
  sorry

/-- Remark 11.6.5 (2): `R` solves problem `A` whenever its subroutine oracle `o` correctly decides
problem `B` on every instance; no decidability of `B` is needed, since correctness is stated for any
correct `Bool`-valued oracle. -/
theorem remark_11_6_5_solve_spec {α : Type u} {β : Type v} {A : α → Prop} {B : β → Prop}
    {len : α → ℕ} (R : Reduction A B len) (o : β → Bool) (horacle : ∀ b : β, o b = true ↔ B b) :
    ∀ a : α, R.solve o a = true ↔ A a :=
  sorry

/-- Remark 11.6.5 (2): the cost function `R.overhead` of the reduction is polynomial time in the
input length. -/
theorem remark_11_6_5_overhead_isPolynomialTime {α : Type u} {β : Type v} {A : α → Prop}
    {B : β → Prop} {len : α → ℕ} (R : Reduction A B len) :
    Ch3.IsPolynomialTime R.overhead :=
  sorry

/-- Remark 11.6.5 (2): the running time of `R`, *not including* the running time of the subroutine
for `B`, is bounded by `R.overhead (len a)` on every oracle and instance. -/
theorem remark_11_6_5_ownTime_le_overhead {α : Type u} {β : Type v} {A : α → Prop}
    {B : β → Prop} {len : α → ℕ} (R : Reduction A B len) :
    ∀ (o : β → Bool) (a : α), Reduction.ownTime R o a ≤ R.overhead (len a) :=
  sorry

-- Canonical reusable API of the chapter owner for this reducibility notion.
#check @Ch11.Reduction
#check @Ch11.Reduction.ofSolver
#check @Ch11.Reduction.toReducible
#check @Ch11.Reduction.steps_le_overhead
#check @Ch11.DeterministicPolyTimeReducible
#check @Ch3.IsPolynomialTime
#check @ManyOneReducible
#check @Turing.TM2ComputableInPolyTime

end Ch11

end

@[expose] public section
open scoped ENNReal
namespace AntStatements.Ch11
open ANTLocal.IntRAM ANTLocal.RandomIntRAM

/-- A correct subroutine provides an encoded solution to each valid search
instance. Its own time is excluded from the calling program's time. -/
def SourceSearchOracle (B : List ℤ → List ℤ → Prop) (O : Oracles) : Prop :=
  ∀ x, (∃ y, B x y) → ∃ y, B x y ∧ O 0 (serialize x) = serialize y

def SourceOracleCallsValid (B : List ℤ → List ℤ → Prop)
    (program : ANTLocal.RandomIntRAM.Program) (O : Oracles) (input : List ℤ) : Prop :=
  ∀ fuel s, s ∈ (ANTLocal.RandomIntRAM.run program O input fuel).support →
    s.status = .running →
    ∀ key start len dest,
      program.getD s.core.pc (.deterministic .halt) = .oracle key start len dest →
      ∃ addr length output : ℕ,
        read s.core.memory start = some (addr : ℤ) ∧
        read s.core.memory len = some (length : ℤ) ∧
        read s.core.memory dest = some (output : ℤ) ∧
        key = 0 ∧
        ∃ x y : List ℤ, B x y ∧ length = (serialize x).length ∧
          (List.range length).map (fun i => s.core.memory (addr + i)) = serialize x

def SourceDeterministicReductionWith
    (program : ANTLocal.RandomIntRAM.Program) (A B : List ℤ → List ℤ → Prop)
    (C d K e : ℕ) : Prop :=
  (∀ dest, ANTLocal.RandomIntRAM.Instr.bit dest ∉ program) ∧
  ∀ O, SourceSearchOracle B O → ∀ input, (∃ out, A input out) →
    SourceOracleCallsValid B program O input ∧
    ExpectedOracleWithin program O input (A input)
      (K * ((serialize input).length + 1)^e : ℝ≥0∞) C d

def SourceDeterministicPolyReducible (A B : List ℤ → List ℤ → Prop) : Prop :=
  ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ,
    SourceDeterministicReductionWith program A B C d K e

end AntStatements.Ch11
end
