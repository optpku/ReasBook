/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1_Splits
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_3_Carmichael
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_4_2_ExponentMultiple_Problem
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The exponent-multiple factoring problem and the Carmichael `λ(n) ∣ n - 1` bridge

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 339.



Here the exponent of the unit group `(ZMod n)ˣ` is the source's `λ(n)`, owned by mathlib as
`Monoid.exponent (ZMod n)ˣ`. This module owns the reusable primitives behind the source's general
case:

The admissibility condition `Ch10.expMultipleFactorProblem n f` and the multiple-indexed problem
`Ch10.exponentMultipleFactorProblem f` live in the directly importable foundation module
`Ch10/Theorem_10_4_2_ExponentMultiple_Problem.lean`, shared with Theorem 10.4.1. This module adds
the Carmichael bridge and the reduction clauses.
* `Ch10.exponent_dvd_of_carmichael`, the bridge turning the source's Carmichael condition
  `L_n = Z*_n` — "`n - 1` kills `(ZMod n)ˣ`" — into the multiple
  `Monoid.exponent (ZMod n)ˣ ∣ n - 1`. The named Carmichael predicate is the canonical chapter
  owner `Ch10.IsCarmichael` (`Ch10/Definition_10_1_3_Carmichael.lean`, source §10.2,
  Definition 10.1.3), imported here and bridged through `Ch10.isCarmichael_iff_probablePrime`; this
  module does not re-declare it.

These primitives are reused by `Ch10/Theorem_10_4_2.lean` and by later §10.4 items (Algorithms
10.4.2/10.4.5, Lemmas 10.4.3–10.4.7, Exercise 10.4.2).

The two bridge lemmas below formalize the Carmichael input case.
-/

@[expose] public section

namespace Ch10

/-- The source's "in particular Carmichael" bridge: if `n - 1` kills the unit group `(ZMod n)ˣ`,
i.e. `a ^ (n - 1) = 1` for every unit `a` — the source's Carmichael condition `L_n = Z*_n` — then
`n - 1` is a multiple of the exponent `λ(n) = Monoid.exponent (ZMod n)ˣ`. The named-predicate form
is recovered from `Ch10.IsCarmichael` through `Ch10.isCarmichael_iff_probablePrime`. -/
theorem exponent_dvd_of_carmichael {n : ℕ}
    (h : ∀ a : (ZMod n)ˣ, a ^ (n - 1) = 1) :
    Monoid.exponent (ZMod n)ˣ ∣ n - 1 := by
  exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr h

/-- Carmichael numbers satisfy the admissibility condition of §10.4's general case with
`f = n - 1`: `Ch10.isCarmichael_iff_probablePrime` gives `a ^ (n - 1) = 1` for every unit
`a : (ZMod n)ˣ`, so `Ch10.exponent_dvd_of_carmichael` yields `λ(n) ∣ n - 1`; the composite
condition `Ch10.isCarmichael_not_prime` gives `1 < n`, and `n - 1 ≠ 0` follows from
`2 ≤ n - 1`; the exponent `λ(n)` is nonzero because it divides the positive integer `n - 1`. Hence
`Ch10.expMultipleFactorProblem n (n - 1)`. -/
theorem expMultipleFactorProblem_of_carmichael {n : ℕ} (h : Ch10.IsCarmichael n) :
    expMultipleFactorProblem n (n - 1) := by
  have hn := (isCarmichael_not_prime n h).2
  have hnon : n - 1 ≠ 0 := by omega
  have hmultiple : Monoid.exponent (ZMod n)ˣ ∣ n - 1 := by
    apply exponent_dvd_of_carmichael
    intro a
    apply Units.ext
    have hf : (a : ZMod n) ∈ fermatSet n := by
      rw [isCarmichael_fermatSet_eq n h]
      exact ⟨a, rfl⟩
    simpa using ((mem_fermatSet n (a : ZMod n)).mp hf).2
  refine ⟨by omega, ?_, hmultiple, hnon⟩
  intro hzero
  exact hnon (by simpa [hzero] using hmultiple)

end Ch10

-- Reused canonical owners behind the statement (existing mathlib API, no new declarations).
#check @Monoid.exponent
#check @Monoid.exponent_dvd
#check @Monoid.exponent_dvd_iff_forall_pow_eq_one
#check @Monoid.exponent_dvd_of_forall_pow_eq_one
#check @Monoid.exponent_ne_zero
#check @Monoid.ExponentExists
#check @SearchProblem
#check @SearchReducible
#check @Ch10.factorizationProblem
#check @Ch10.splits
