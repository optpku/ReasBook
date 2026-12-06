/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_4_Ddf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1

/-!
# Exercise 20.5.4: halting Algorithm DDF as soon as `2k > deg(f)`

This target file records source Exercise 20.5.4 (printed as Exercise 20.6), inside §20.4.3
"Analysis of the whole algorithm" of Shoup, *A Computational Introduction to Number Theory and
Algebra*. Algorithm DDF (§20.4.1) factors a monic square-free `f ∈ F[X]` of degree `ℓ > 0` into
distinct-degree factors using the main loop

`while f ≠ 1 do h ← h^q mod f; k ← k + 1; g ← gcd(h - X, f);`
`if g ≠ 1 then append (g, k) to L; f ← f / g; h ← h mod f`.

The exercise asks to modify the main loop so that it "halts as soon as `2k > deg(f)`". The
main-loop state, its single iteration `ddfStep`, the loop guard `ddfCond` (`2k ≤ deg(f)`), the
halting criterion `ddfHalt` (`2k > deg(f)`), the degree multiset `irreducibleFactorDegrees`, the
reachability invariant `DdfReachable`, and `DdfState.halt_criterion` live in the reusable foundation
`Ch20.Exercise_20_5_4_Ddf`. That foundation also owns the modification itself as concrete data:
the modified iteration `ddfRunStep q`, which is the source loop body `ddfStep q` while
`2k ≤ deg(f)` and the identity once `2k > deg(f)`, the modified run `ddfModifiedRun q s n`, and
the first halting iteration `ddfHaltIndex q s` with its specification `ddfHaltIndex_spec`.

The labeled entries here record the exercise: the modified iteration differs from the source loop
body only in the guard, and, once the criterion is reached at the state after the first modified
step, the modified loop halts at `ddfHaltIndex q s`, with no earlier halting iteration. The firing
condition is stated explicitly: `0 < s.k` (the index has already been incremented by the source's
`k ← k + 1` stage, so `2k > deg(f)` is asked of the next iteration rather than of the current
state) together with `ddfHalt (ddfStep q s)`. A reachable state alone does not force the criterion
to fire: for `f = X ^ 3 - X`, `k = 1`, one has `2k ≤ deg(f)` while all factor degrees exceed `k`.
-/

open Polynomial UniqueFactorizationMonoid

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F[X]]

/-- Exercise 20.5.4 (1) (source: "Show how to modify Algorithm DDF so that the main loop halts as
soon as `2k > deg(f)`"): the source's loop body is unchanged — as long as the halting criterion
`2k > deg(f)` fails, one iteration of the modified loop is one iteration of the source main loop
`ddfStep` — so the modification is purely the replacement of the guard `while f ≠ 1` by
`2k ≤ deg(f)`. (The source's `mod f` is represented by `ddfStep`'s remainder `%`; the monic
counterpart `%ₘ` is the separate foundation loop of `Ch20.Remark_20_5_1_DdfLoop`.) -/
theorem exercise_20_5_4_modified_steps (q : Nat) (s : DdfState F) (h : ¬ ddfHalt s) :
    ddfRunStep q s = ddfStep q s :=
  sorry

/-- Exercise 20.5.4 (2) (source: "Show how to modify Algorithm DDF so that the main loop halts as
soon as `2k > deg(f)`"): on a reachable state `s` — the standing shape of a main-loop state
produced by the source's `f ← f / g` stage — at which the criterion `2k > deg(f)` is reached after
the source increments the index and runs one loop body, i.e. `0 < s.k` and `ddfHalt (ddfStep q s)`,
the modified main loop halts at `ddfHaltIndex q s`. This is the halting half of the "halts as soon
as" content of the modification, and a thin bridge to `ddfHaltIndex_spec`; the hypotheses are the
source's firing condition, not consequences of `DdfReachable` alone. -/
theorem exercise_20_5_4_halt_index_spec (q : Nat) (s : DdfState F) (hreach : DdfReachable s)
    (hk : 0 < s.k) (hfire : ddfHalt (ddfStep q s)) :
    ddfHalt (ddfModifiedRun q s (ddfHaltIndex q s)) :=
  sorry

/-- Exercise 20.5.4 (3) (source: "Show how to modify Algorithm DDF so that the main loop halts as
soon as `2k > deg(f)`"): under the same reachable-state firing condition `0 < s.k` and
`ddfHalt (ddfStep q s)`, the modified main loop does not halt at any iteration earlier than
`ddfHaltIndex q s`. This is the "as soon as" (no earlier iteration) half of the modification, and a
thin bridge to `ddfHaltIndex_minimal`. -/
theorem exercise_20_5_4_no_earlier_halt (q : Nat) (s : DdfState F) (hreach : DdfReachable s)
    (hk : 0 < s.k) (hfire : ddfHalt (ddfStep q s)) :
    ∀ m < ddfHaltIndex q s, ¬ ddfHalt (ddfModifiedRun q s m) :=
  sorry

/- The DDF main-loop state, its loop body, and the modified loop-control API of the foundation
module. -/
#check @ddfRunStep
#check @ddfModifiedRun
#check @ddfHaltIndex
#check @ddfHaltIndex_spec
#check @ddfHaltIndex_halts
#check @ddfHaltIndex_def
#check @ddfHaltIndex_minimal
#check @ddfHaltIndex_le_one
#check @ddfRunHalt_exists
#check @ddfRunHalt_one_iff
#check @ddfRunStep_of_halt
#check @ddfRunStep_of_not_halt
#check @ddfModifiedRun_zero
#check @ddfModifiedRun_succ

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Ch20
namespace EdFComplexity
noncomputable def earlyDdfOutput {F : Type*} [Field F] [Fintype F] [DecidableEq F[X]]
    (D : DdfLoop F) : List (F[X] × ℕ) :=
  let q := Fintype.card F
  let start := ddfInit D
  let stopped := ddfModifiedRun q start (ddfHaltIndex q start)
  if stopped.f = 1 then stopped.L else stopped.L ++ [(stopped.f, stopped.f.natDegree)]

theorem early_ddf_run_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F[X]]
    (D : DdfLoop F) :
    let q := Fintype.card F
    let start := ddfInit D
    let n := ddfHaltIndex q start
    let stopped := ddfModifiedRun q start n
    n ≤ D.f.natDegree / 2 + 1 ∧ ddfHalt stopped ∧
      (∀ i < n, ¬ ddfHalt (ddfModifiedRun q start i)) ∧
      (stopped.f = 1 ∨ Irreducible stopped.f) ∧
      distinctDegreeDecomposition D.f (earlyDdfOutput D) := by sorry
end EdFComplexity
