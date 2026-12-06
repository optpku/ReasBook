/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_4_Ddf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_2_EqualDegreeFactorization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.Polynomial.Monic

/-! DDF outputs are monic products of distinct normalized irreducible
factors of one common degree, PDF pp. 547–548. The actual loop's field
size is required for its output laws. The empty product 1 satisfies the
factor-shape predicate for every k. -/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F]

noncomputable def ddfNormalizedFactors (p : F[X]) : Multiset F[X] := by
  classical
  exact UniqueFactorizationMonoid.normalizedFactors p

def IsDistinctDegreeFactorOf (p : F[X]) (k : Nat) : Prop :=
  p.Monic ∧ (∀ r ∈ ddfNormalizedFactors p, r.Monic ∧ r.natDegree = k) ∧
    ((ddfNormalizedFactors p).filter (fun r ↦ r.natDegree = k)).Nodup ∧
      Associated (ddfNormalizedFactors p).prod p

theorem isDistinctDegreeFactorOf_iff (p : F[X]) (k : Nat) :
    IsDistinctDegreeFactorOf p k ↔
      p.Monic ∧ (∀ r ∈ ddfNormalizedFactors p, r.Monic ∧ r.natDegree = k) ∧
        ((ddfNormalizedFactors p).filter (fun r ↦ r.natDegree = k)).Nodup ∧
          Associated (ddfNormalizedFactors p).prod p :=
  sorry

theorem IsDistinctDegreeFactorOf.spec {p : F[X]} {k : Nat}
    (h : IsDistinctDegreeFactorOf p k) :
    p.Monic ∧ (∀ r ∈ ddfNormalizedFactors p, r.Monic ∧ r.natDegree = k) ∧
      ((ddfNormalizedFactors p).filter (fun r ↦ r.natDegree = k)).Nodup ∧
        Associated (ddfNormalizedFactors p).prod p :=
  sorry

theorem IsDistinctDegreeFactorOf.monic_factor {p : F[X]} {k : Nat}
    (h : IsDistinctDegreeFactorOf p k) {r : F[X]} (hr : r ∈ ddfNormalizedFactors p) :
    r.Monic :=
  sorry

theorem IsDistinctDegreeFactorOf.natDegree_factor {p : F[X]} {k : Nat}
    (h : IsDistinctDegreeFactorOf p k) {r : F[X]} (hr : r ∈ ddfNormalizedFactors p) :
    r.natDegree = k :=
  sorry

theorem IsDistinctDegreeFactorOf.monic {p : F[X]} {k : Nat} (h : IsDistinctDegreeFactorOf p k) :
    p.Monic :=
  sorry

noncomputable def IsDistinctDegreeFactorOf.irreducibles (p : F[X]) (k : Nat) : Multiset F[X] :=
  (ddfNormalizedFactors p).filter (fun r ↦ r.natDegree = k)

section FinsetView

variable [DecidableEq F[X]]

noncomputable def IsDistinctDegreeFactorOf.toFinset (p : F[X]) (k : Nat) : Finset F[X] :=
  (IsDistinctDegreeFactorOf.irreducibles p k).toFinset

theorem IsDistinctDegreeFactorOf.toFinset_prod {p : F[X]} {k : Nat}
    (h : IsDistinctDegreeFactorOf p k) :
    Associated ((IsDistinctDegreeFactorOf.toFinset p k).prod (fun g ↦ g)) p :=
  sorry

end FinsetView

theorem IsDistinctDegreeFactorOf.irreducibles_eq {p : F[X]} {k : Nat}
    (h : IsDistinctDegreeFactorOf p k) :
    IsDistinctDegreeFactorOf.irreducibles p k = ddfNormalizedFactors p :=
  sorry

theorem IsDistinctDegreeFactorOf.irreducibles_prod {p : F[X]} {k : Nat}
    (h : IsDistinctDegreeFactorOf p k) :
    Associated (IsDistinctDegreeFactorOf.irreducibles p k).prod p :=
  sorry

theorem isDistinctDegreeFactorOf_one (k : Nat) :
    IsDistinctDegreeFactorOf (1 : F[X]) k := sorry

theorem irreducibleFactorDegrees_eq {p : F[X]} {k : Nat}
    (h : IsDistinctDegreeFactorOf p k) {n : Nat}
    (hn : (ddfNormalizedFactors p).card = n) :
    irreducibleFactorDegrees p = Multiset.replicate n k :=
  sorry

variable {F : Type u} [Field F] [DecidableEq F[X]] in

theorem ddfFactorList_isDistinctDegreeFactorOf [Fintype F] (q : Nat) (hq : q = Fintype.card F)
    (D : DdfLoop F) (p : F[X] × Nat)
    (hp : p ∈ ddfFactorList q D) : IsDistinctDegreeFactorOf p.1 p.2 :=
  sorry

variable {F : Type u} [Field F] [DecidableEq F[X]] in

theorem ddfFactorList_degree_mem [Fintype F] (q : Nat) (hq : q = Fintype.card F)
    (D : DdfLoop F) (p : F[X] × Nat)
    (hp : p ∈ ddfFactorList q D) :
    p.2 ∈ irreducibleFactorDegrees p.1 :=
  sorry

variable {F : Type u} [Field F] [DecidableEq F[X]] in

theorem ddfFactorList_cover [Fintype F] (D : DdfLoop F) :
    Associated ((ddfFactorList (Fintype.card F) D).map Prod.fst).prod D.f :=
  sorry

end EdFComplexity

end
