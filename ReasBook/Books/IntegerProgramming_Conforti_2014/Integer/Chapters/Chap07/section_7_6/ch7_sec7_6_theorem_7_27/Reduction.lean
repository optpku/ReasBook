/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.OracleModel

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.QueryCount

/- Historical types retained for compatibility only. The free runtime fields
cannot certify an algorithm. The actual input/output contracts follow below. -/
section Theorem727

variable {n : ℕ}

/-- An oracle-polynomial-time reduction from weak separation to weak optimization on the same
circumscribed convex set records the induced optimization solver together with polynomial bounds
for oracle-query size, oracle-call count, and overhead. -/
structure WeakOptimizationFromWeakSeparation
    (K : CircumscribedConvexSet n) where
  solveWithOracle : WeakSeparationSolver K → WeakOptimizationSolver K
  oracleQueryBound : Polynomial ℕ
  oracleCallBound : Polynomial ℕ
  overhead : Polynomial ℕ
  runtime_le (oracle : WeakSeparationSolver K) (query : WeakOptimizationQuery n) :
    (solveWithOracle oracle).runtime query ≤
      overhead.eval (K.weakOptimizationEncodingSize query) +
        oracleCallBound.eval (K.weakOptimizationEncodingSize query) *
          oracle.time_bound.eval
            (oracleQueryBound.eval (K.weakOptimizationEncodingSize query))

/-- The weak optimization problem for a circumscribed convex set is oracle-polynomial-time
solvable from a weak separation oracle when such a reduction owner exists. -/
abbrev HasOraclePolynomialTimeWeakOptimizationProblem
    (K : CircumscribedConvexSet n) : Prop :=
  Nonempty (WeakOptimizationFromWeakSeparation K)

/-- Expanding `HasOraclePolynomialTimeWeakOptimizationProblem K` recalls the canonical weak
optimization-from-separation reduction owner. -/
theorem hasOraclePolynomialTimeWeakOptimizationProblem_iff
    (K : CircumscribedConvexSet n) :
    HasOraclePolynomialTimeWeakOptimizationProblem K ↔
      Nonempty (WeakOptimizationFromWeakSeparation K) := by
  rfl

/-- An oracle-polynomial-time reduction from weak optimization to weak separation on the same
circumscribed convex set records the induced separation solver together with polynomial bounds
for oracle-query size, oracle-call count, and overhead. -/
structure WeakSeparationFromWeakOptimization
    (K : CircumscribedConvexSet n) where
  solveWithOracle : WeakOptimizationSolver K → WeakSeparationSolver K
  oracleQueryBound : Polynomial ℕ
  oracleCallBound : Polynomial ℕ
  overhead : Polynomial ℕ
  runtime_le (oracle : WeakOptimizationSolver K) (query : WeakSeparationQuery n) :
    (solveWithOracle oracle).runtime query ≤
      overhead.eval (K.weakSeparationEncodingSize query) +
        oracleCallBound.eval (K.weakSeparationEncodingSize query) *
          oracle.time_bound.eval
            (oracleQueryBound.eval (K.weakSeparationEncodingSize query))

/-- The weak separation problem for a circumscribed convex set is oracle-polynomial-time solvable
from a weak optimization oracle when such a reduction owner exists. -/
abbrev HasOraclePolynomialTimeWeakSeparationProblem
    (K : CircumscribedConvexSet n) : Prop :=
  Nonempty (WeakSeparationFromWeakOptimization K)

/-- Expanding `HasOraclePolynomialTimeWeakSeparationProblem K` recalls the canonical weak
separation-from-optimization reduction owner. -/
theorem hasOraclePolynomialTimeWeakSeparationProblem_iff
    (K : CircumscribedConvexSet n) :
    HasOraclePolynomialTimeWeakSeparationProblem K ↔
      Nonempty (WeakSeparationFromWeakOptimization K) := by
  rfl

end Theorem727

/-! The source problems on printed pages 313–314. Use Euclidean balls, arbitrary
convex sets, and plain oracle answers. The algorithm sees no set argument,
membership predicate or proofs. In particular an empty inner set is an
admissible answer to WOPT for *every* objective. -/
namespace Weak727
open EllipsoidCut EncodingSize
open FixedQuery (realVec)
variable {n : ℕ}

def circumscribed (K : Set (V n)) (R : ℚ) : Prop :=
  0 < n ∧ 0 < R ∧ Convex ℝ K ∧ K ⊆ ball 0 R

def near (K : Set (V n)) (ε : ℝ) : Set (V n) :=
  {y | ∃ x ∈ K, y ∈ ball x ε}

def core (K : Set (V n)) (ε : ℝ) : Set (V n) :=
  {x | ball x ε ⊆ K}

def validOpt (K : Set (V n)) (q : WeakOptimizationQuery n) : Option (Vec n) → Prop
  | none => core K q.epsilon = ∅
  | some y => realVec y ∈ near K q.epsilon ∧ ∀ x ∈ core K q.epsilon,
      realVec q.objective ⬝ᵥ x ≤ realVec q.objective ⬝ᵥ realVec y + q.epsilon

def validSep (K : Set (V n)) (q : WeakSeparationQuery n) : Option (Vec n) → Prop
  | none => realVec q.point ∈ near K q.delta
  | some a => (∀ i, |a i| ≤ 1) ∧ (∃ i, |a i| = 1) ∧
      ∀ x ∈ K, realVec a ⬝ᵥ x ≤ realVec a ⬝ᵥ realVec q.point + q.delta

abbrev OptOracle (n : ℕ) := WeakOptimizationQuery n → Option (Vec n)
abbrev SepOracle (n : ℕ) := WeakSeparationQuery n → Option (Vec n)

def outputSize : Option (Vec n) → ℕ
  | none => 1
  | some x => 1 + rationalVector x

def isOptOracle (K : Set (V n)) (R : ℚ) (o : OptOracle n) :=
  (∀ q, validOpt K q (o q)) ∧ ∃ p : Polynomial ℕ, ∀ q,
    outputSize (o q) ≤ p.eval (n + rational R + q.encodingSize)

lemma singleton_no_core (x : V 1) {ε : ℝ} (hε : 0 < ε) :
    core {x} ε = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have he : z = x := hz (center_mem z _)
  subst z
  have hy : (fun i => x i + ε) ∈ ball x ε := by
    simp [ball,dotProduct,pow_two]
  have he' : (fun i => x i + ε) = x := hz hy
  have hh : x 0 + ε = x 0 := congrFun he' 0
  linarith

theorem singleton_oracle (x : V 1) :
    isOptOracle {x} 1 (fun _ => none) := by
  refine ⟨fun q => singleton_no_core x (by exact_mod_cast q.epsilon_pos), 1, ?_⟩
  intro q
  simp [outputSize]

def originQuery : WeakSeparationQuery 1 := ⟨0,1/2,by norm_num⟩

theorem incompatible :
    ¬ ∃ a, validSep {(fun _ => 1 : V 1)} originQuery a ∧
      validSep {(fun _ => -1 : V 1)} originQuery a := by
  rintro ⟨_|a,hp,hm⟩
  · norm_num [validSep,near,originQuery,realVec,ball,dotProduct] at hp
  · obtain ⟨_,⟨i,hi⟩,h⟩ := hp
    have h₁ := h _ rfl
    have h₂ := hm.2.2 _ rfl
    have hsat : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [Subsingleton.elim i 0] at hsat
    norm_num [originQuery,realVec,dotProduct] at h₁ h₂
    rcases le_total 0 (a 0 : ℝ) with h|h
    · rw [abs_of_nonneg h] at hsat
      linarith
    · rw [abs_of_nonpos h] at hsat
      linarith

/-- No uniform oracle functional even with unlimited calls and computation.
The radius, dimension, query and entire oracle agree in the two instances. -/
theorem no_separation_from_optimization :
    ¬ ∃ A : ℚ → OptOracle 1 → SepOracle 1, ∀ (K : Set (V 1)) (R : ℚ),
      circumscribed K R → ∀ o, isOptOracle K R o → ∀ q, validSep K q (A R o q) := by
  rintro ⟨A,h⟩
  apply incompatible
  refine ⟨A 1 (fun _ => none) originQuery, ?_, ?_⟩
  · apply h _ _ _ _ (singleton_oracle _) _
    exact ⟨by decide,by norm_num,convex_singleton _,by simp [ball,dotProduct]⟩
  · apply h _ _ _ _ (singleton_oracle _) _
    exact ⟨by decide,by norm_num,convex_singleton _,by simp [ball,dotProduct]⟩

end Weak727
