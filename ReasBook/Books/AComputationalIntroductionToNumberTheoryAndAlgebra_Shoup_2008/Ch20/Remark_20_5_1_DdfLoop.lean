/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_4_Ddf
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! Actual Algorithm DDF, PDF pp. 547–548.
The source loop first powers h, then computes its monic gcd. Its
source-regime number of iterations is at most the original degree.
The total bounded search is defined on arbitrary q and state, with a
fallback rather than an invented termination proof for arbitrary inputs. -/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F[X]]

structure DdfLoop (F : Type u) [Field F] [DecidableEq F[X]] where

  f : F[X]

  monic : f.Monic

  squarefree : Squarefree f

  degree_pos : 0 < f.natDegree

def DdfLoop.ofData (f : F[X]) (hf : f.Monic) (hsf : Squarefree f) (hdeg : 0 < f.natDegree) :
    DdfLoop F :=
  ⟨f, hf, hsf, hdeg⟩

noncomputable def ddfGcdMod (q : ℕ) (s : DdfState F) : F[X] :=
  ddfGcd q s

noncomputable def ddfStepMod (q : Nat) (s : DdfState F) : DdfState F :=
  ddfStep q s

theorem ddfStepMod_f (q : Nat) (s : DdfState F) :
    (ddfStepMod q s).f = if ddfGcdMod q s = 1 then s.f else s.f / ddfGcdMod q s :=
  sorry

theorem ddfStepMod_L (q : Nat) (s : DdfState F) :
    (ddfStepMod q s).L = if ddfGcdMod q s = 1 then s.L else s.L ++ [(ddfGcdMod q s, s.k + 1)] :=
  sorry

theorem ddfStepMod_h (q : Nat) (s : DdfState F) :
    (ddfStepMod q s).h =
      if ddfGcdMod q s = 1 then (s.h ^ q) %ₘ s.f
      else ((s.h ^ q) %ₘ s.f) %ₘ (s.f / ddfGcdMod q s) :=
  sorry

theorem ddfStepMod_k (q : Nat) (s : DdfState F) :
    (ddfStepMod q s).k = s.k + 1 :=
  sorry

noncomputable def ddfInit (D : DdfLoop F) : DdfState F :=
  ⟨D.f, [], X %ₘ D.f, 0⟩

noncomputable def ddfRun (q : Nat) (D : DdfLoop F) (n : Nat) : DdfState F :=
  (fun state ↦ if state.f = 1 then state else ddfStepMod q state)^[n] (ddfInit D)

theorem ddfRun_succ (q : Nat) (D : DdfLoop F) (n : Nat) :
    ddfRun q D (n + 1) =
      if (ddfRun q D n).f = 1 then ddfRun q D n
      else ddfStepMod q (ddfRun q D n) := sorry

theorem quotient_monic {f g : F[X]} (hf : f.Monic) (hg : g.Monic) (hdiv : g * (f / g) = f) :
    (f / g).Monic :=
  sorry

theorem quotient_squarefree {f g : F[X]} (hsf : Squarefree f) (hfg : g ∣ f) :
    Squarefree (f / g) :=
  sorry

theorem quotient_degree_pos {f g : F[X]} (hdiv : g * (f / g) = f) (hfn : f ≠ 0)
    (hdeg : 1 ≤ (f / g).natDegree) :
    0 < (f / g).natDegree :=
  sorry

def ddfLoopGuard (s : DdfState F) : Prop :=
  s.f ≠ 1

theorem ddfLoopGuard_iff (s : DdfState F) :
    ddfLoopGuard s ↔ s.f ≠ 1 :=
  sorry

noncomputable instance ddfLoopGuardDecidable (s : DdfState F) : Decidable (ddfLoopGuard s) :=
  decidable_of_iff (s.f ≠ 1) (ddfLoopGuard_iff s).symm

noncomputable def ddfStepsFrom (q : Nat) (s : DdfState F) : Nat := by
  classical
  let advance := fun state : DdfState F ↦
    if state.f = 1 then state else ddfStepMod q state
  exact ((List.range (s.f.natDegree + 2)).find?
    (fun i ↦ ((advance^[i]) s).f = 1)).getD (s.f.natDegree + 1)

theorem ddfStepsFrom_def (q : Nat) (s : DdfState F) :
    ddfStepsFrom q s ≤ s.f.natDegree + 1 := sorry

noncomputable def ddfLoopLength (q : Nat) (D : DdfLoop F) : Nat :=
  ddfStepsFrom q (ddfInit D)

theorem ddfLoopLength_def (q : Nat) (D : DdfLoop F) :
    ddfLoopLength q D = ddfStepsFrom q (ddfInit D) :=
  sorry

noncomputable def ddfFactorList (q : Nat) (D : DdfLoop F) : List (F[X] × Nat) :=
  (ddfRun q D (ddfLoopLength q D)).L

theorem ddfFactorList_def (q : Nat) (D : DdfLoop F) :
    ddfFactorList q D = (ddfRun q D (ddfLoopLength q D)).L :=
  sorry

theorem ddfFactorList_final [Fintype F] (D : DdfLoop F) :
    ddfRun (Fintype.card F) D (ddfLoopLength (Fintype.card F) D + 1) =
      ddfRun (Fintype.card F) D (ddfLoopLength (Fintype.card F) D) := sorry

end EdFComplexity
