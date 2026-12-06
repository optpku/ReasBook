/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.Data.Multiset.Basic

/-! DDF source body, PDF pp. 547–548, and its early-halting modification,
PDF p. 552. The body first powers h and then takes a monic gcd. Bounded
iteration data is kept separate from the source-regime correctness laws. -/

open Polynomial UniqueFactorizationMonoid

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F[X]]

structure DdfState (F : Type u) [Field F] [DecidableEq F[X]] where

  f : F[X]

  L : List (F[X] × Nat)

  h : F[X]

  k : Nat

def DdfState.ofData (f : F[X]) (L : List (F[X] × Nat)) (h : F[X]) (k : Nat) : DdfState F :=
  ⟨f, L, h, k⟩

noncomputable def ddfGcd (q : ℕ) (s : DdfState F) : F[X] :=
  let g := EuclideanDomain.gcd (((s.h ^ q) %ₘ s.f) - (X : F[X])) s.f
  g * C g.leadingCoeff⁻¹

noncomputable def ddfStep (q : Nat) (s : DdfState F) : DdfState F :=
  let h := (s.h ^ q) %ₘ s.f
  let g := ddfGcd q s
  if g = 1 then ⟨s.f, s.L, h, s.k + 1⟩
  else
    let remainder := s.f / g
    ⟨remainder, s.L ++ [(g, s.k + 1)], h %ₘ remainder, s.k + 1⟩

theorem ddfStep_fst (q : Nat) (s : DdfState F) :
    (ddfStep q s).f = if ddfGcd q s = 1 then s.f else s.f / ddfGcd q s :=
  sorry

theorem ddfStep_snd (q : Nat) (s : DdfState F) :
    (ddfStep q s).L = if ddfGcd q s = 1 then s.L else s.L ++ [(ddfGcd q s, s.k + 1)] :=
  sorry

theorem ddfStep_k (q : Nat) (s : DdfState F) :
    (ddfStep q s).k = s.k + 1 :=
  sorry

def ddfCond (s : DdfState F) : Prop :=
  2 * s.k ≤ s.f.natDegree

theorem ddfCond_ofData (s : DdfState F) :
    ddfCond s ↔ 2 * s.k ≤ s.f.natDegree :=
  sorry

def ddfHalt (s : DdfState F) : Prop :=
  ¬ ddfCond s

theorem ddfHalt_ofData (s : DdfState F) :
    ddfHalt s ↔ 2 * s.k > s.f.natDegree :=
  ⟨fun h ↦ Nat.lt_of_not_le h, fun h ↦ Nat.not_le_of_gt h⟩

noncomputable def irreducibleFactorDegrees (f : F[X]) : Multiset Nat :=
  (UniqueFactorizationMonoid.factors f).map Polynomial.natDegree

theorem irreducibleFactorDegrees_def (f : F[X]) :
    irreducibleFactorDegrees f = (UniqueFactorizationMonoid.factors f).map Polynomial.natDegree :=
  sorry

def DdfReachable (s : DdfState F) : Prop :=
  s.f ≠ 0 ∧ Squarefree s.f ∧
    ∀ d ∈ irreducibleFactorDegrees s.f, s.k < d

theorem ddfReachable_iff (s : DdfState F) :
    DdfReachable s ↔
      s.f ≠ 0 ∧ Squarefree s.f ∧ ∀ d ∈ irreducibleFactorDegrees s.f, s.k < d :=
  sorry

theorem DdfState.halt_criterion (s : DdfState F) (hreach : DdfReachable s) :
    ddfHalt s → IsUnit s.f ∨ Irreducible s.f :=
  sorry

theorem ddfHalt_invariant (q : Nat) (s : DdfState F) (hreach : DdfReachable s) :
    ddfHalt s → ddfHalt (ddfStep q s) :=
  sorry

open scoped Classical in

noncomputable def ddfRunStep (q : Nat) (s : DdfState F) : DdfState F :=
  if ddfHalt s then s else ddfStep q s

noncomputable def ddfModifiedRun (q : Nat) (s : DdfState F) (n : Nat) : DdfState F :=
  (ddfRunStep q)^[n] s

def ddfRunHalt (q : Nat) (s : DdfState F) (i : Nat) : Prop :=
  ddfHalt (ddfModifiedRun q s i)

open scoped Classical in

theorem ddfStep_fst_of_halt (q : Nat) (s : DdfState F) (hreach : DdfReachable s)
    (hhalt : ddfHalt s) :
    (ddfStep q s).f = s.f ∨ IsUnit (ddfStep q s).f := sorry

theorem ddfModifiedRun_two (q : Nat) (s : DdfState F)
    (hhalt : ddfHalt (ddfRunStep q s)) :
    ddfModifiedRun q s 2 = ddfModifiedRun q s 1 := sorry

theorem ddfModifiedRun_eq_one (q : Nat) (s : DdfState F)
    (hhalt : ddfHalt (ddfRunStep q s)) {n : Nat} (hn : 0 < n) :
    ddfModifiedRun q s n = ddfRunStep q s := sorry

theorem ddfModifiedRun_one (q : Nat) (s : DdfState F) :
    ddfModifiedRun q s 1 = ddfRunStep q s := sorry

theorem ddfRunStep_of_halt (q : Nat) (s : DdfState F) (h : ddfHalt s) :
    ddfRunStep q s = s := sorry

theorem ddfRunStep_of_not_halt (q : Nat) (s : DdfState F) (h : ¬ ddfHalt s) :
    ddfRunStep q s = ddfStep q s := sorry

theorem ddfModifiedRun_zero (q : Nat) (s : DdfState F) : ddfModifiedRun q s 0 = s := sorry

theorem ddfModifiedRun_succ (q : Nat) (s : DdfState F) (n : Nat) :
    ddfModifiedRun q s (n + 1) = ddfRunStep q (ddfModifiedRun q s n) := sorry

open scoped Classical in

noncomputable def ddfRunHaltDecidable (q : Nat) (s : DdfState F) (i : Nat) :
    Decidable (ddfRunHalt q s i) :=
  decidable_of_iff (2 * (ddfModifiedRun q s i).k > (ddfModifiedRun q s i).f.natDegree)
    (ddfHalt_ofData (ddfModifiedRun q s i)).symm

noncomputable def ddfHaltIndex (q : Nat) (s : DdfState F) : Nat :=
  letI := ddfRunHaltDecidable q s
  if h : ∃ i ≤ 2 * s.f.natDegree, ddfRunHalt q s i then Nat.find h else 0

theorem ddfHaltIndex_def (q : Nat) (s : DdfState F) :
    ddfHaltIndex q s =
      (letI := ddfRunHaltDecidable q s
       if h : ∃ i ≤ 2 * s.f.natDegree, ddfRunHalt q s i then Nat.find h else 0) :=
  sorry

theorem ddfRunHalt_exists (q : Nat) (s : DdfState F) (hk : 0 < s.k)
    (hfire : ddfHalt (ddfStep q s)) :
    ∃ i ≤ 1, ddfRunHalt q s i := sorry

theorem ddfRunHalt_one_iff (q : Nat) (s : DdfState F) :
    ddfRunHalt q s 1 ↔ ddfHalt s ∨ ddfHalt (ddfStep q s) := sorry

theorem ddfHaltIndex_le_one (q : Nat) (s : DdfState F) (hk : 0 < s.k)
    (hfire : ddfHalt (ddfStep q s)) : ddfHaltIndex q s ≤ 1 := sorry

theorem ddfHaltIndex_halts (q : Nat) (s : DdfState F) (hk : 0 < s.k)
    (hfire : ddfHalt (ddfStep q s)) :
    ddfHalt (ddfModifiedRun q s (ddfHaltIndex q s)) := sorry

theorem ddfHaltIndex_minimal (q : Nat) (s : DdfState F) (hreach : DdfReachable s) (hk : 0 < s.k)
    (hfire : ddfHalt (ddfStep q s)) {m : Nat} (hm : m < ddfHaltIndex q s) :
    ¬ ddfHalt (ddfModifiedRun q s m) := sorry

theorem ddfHaltIndex_spec (q : Nat) (s : DdfState F) (hreach : DdfReachable s) (hk : 0 < s.k)
    (hfire : ddfHalt (ddfStep q s)) :
    ddfHalt (ddfModifiedRun q s (ddfHaltIndex q s)) ∧
      ∀ m < ddfHaltIndex q s, ¬ ddfHalt (ddfModifiedRun q s m) := sorry

end EdFComplexity
