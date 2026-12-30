/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_16.ch3_sec3_16_corollary_3_50
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26

open WithLp
open scoped Polar

section Claim2

variable {n : ℕ}

/-- The rational query vector `π` viewed as a point of `ℝ^n`. -/
def rationalLinearQueryPoint (π : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i ↦ (π i : ℝ)

/-- The real linear objective defined by the rational coefficient vector `π` on `ℝ^n`. -/
def rationalLinearObjective
    (π : Fin n → ℚ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rationalLinearQueryPoint π ⬝ᵥ x

/-- Expanding `rationalLinearObjective` yields the dot product with the coerced rational vector.
-/
theorem rationalLinearObjective_eq_dotProduct
    (π : Fin n → ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    rationalLinearObjective π x = rationalLinearQueryPoint π ⬝ᵥ x := by
  rfl

/-- Membership of the rational query point `π` in the polar `P*` is the textbook inequality
`π · x ≤ 1` for all `x ∈ P`. -/
theorem rationalLinearQueryPoint_mem_polar_iff
    (P : Set (EuclideanSpace ℝ (Fin n))) (π : Fin n → ℚ) :
    rationalLinearQueryPoint π ∈ P* ↔
      ∀ x ∈ P, rationalLinearObjective π x ≤ 1 := by
  simpa [rationalLinearObjective, rationalLinearQueryPoint] using
    Set.mem_polar_iff_dotProduct P (rationalLinearQueryPoint π)

open FixedQuery EncodingSize

/-- Claim 2 takes an optimizer that returns an attaining rational point. -/
def Attains (P : Set (EuclideanSpace ℝ (Fin n))) (q : V n) : Action n → Prop
  | .vertex x => rationalLinearQueryPoint x ∈ P ∧
      ∀ z ∈ P, rationalLinearObjective q z ≤ rationalLinearObjective q (rationalLinearQueryPoint x)
  | _ => False

def PolarSeparation (S : Set (EuclideanSpace ℝ (Fin n))) (q : V n) : Action n → Prop
  | .inside => rationalLinearQueryPoint q ∈ S
  | .cut x b => b = 1 ∧ (∀ z ∈ S, rationalLinearObjective x z ≤ 1) ∧
      1 < rationalLinearObjective x (rationalLinearQueryPoint q)
  | _ => False

abbrev PolynomialTimeOptimizationSolver (P : Set (EuclideanSpace ℝ (Fin n))) :=
  CertifiedQueryPlan (Attains P)

/-- Read the attained value once. Charge comparison, branch and output. -/
def polarPost (ans : Action n × ℚ) : Action n × ℕ :=
  match ans.1 with
  | .vertex x =>
    let c := QueryBits.lt 1 ans.2
    if c.1 then (.cut x 1, c.2 + 2 + rationalVector x + rational 1)
    else (.inside, c.2 + 2)
  | _ => (.inside, 1)

lemma polarPost_correct {P : Set (EuclideanSpace ℝ (Fin n))} {q : V n}
    {a : Action n} (ha : Attains P q a) :
    PolarSeparation (P*) q (polarPost (a, answerValue q a)).1 := by
  cases a with
  | vertex x =>
    simp only [Attains] at ha
    have hcast : rationalLinearObjective q (rationalLinearQueryPoint x) =
        ((q ⬝ᵥ x : ℚ) : ℝ) := (FixedQuery.cast_dot q x).symm
    simp only [polarPost, answerValue, QueryBits.lt_iff]
    split
    · rename_i h
      refine ⟨rfl, ?_, ?_⟩
      · intro z hz
        have m := (Set.mem_polar_iff_dotProduct P z).mp hz _ ha.1
        unfold rationalLinearObjective
        rw [dotProduct_comm]
        exact m
      · unfold rationalLinearObjective
        rw [dotProduct_comm]
        change 1 < rationalLinearObjective q (rationalLinearQueryPoint x)
        rw [hcast]
        exact_mod_cast h
    · rename_i h
      apply (rationalLinearQueryPoint_mem_polar_iff P q).mpr
      intro z hz
      apply (ha.2 z hz).trans
      rw [hcast]
      exact_mod_cast le_of_not_gt h
  | _ => contradiction

lemma vertex_size_le (p : Plan n) (q x : V n) (h : (p.run q).1.1 = .vertex x) :
    rationalVector x + rational (p.run q).1.2 ≤ (p.run q).2 := by
  induction p with
  | emit a =>
    cases a <;> simp only [Plan.run, Action.write] at h ⊢ <;> try contradiction
    cases h
    omega
  | test a b yes no ih jh =>
    simp only [Plan.run] at h ⊢
    by_cases hh : (QueryBits.lt b (QueryBits.dot q a).1).1 = true
    · rw [if_pos hh] at h ⊢
      exact (ih h).trans (Nat.le_add_left _ _)
    · rw [if_neg hh] at h ⊢
      exact (jh h).trans (Nat.le_add_left _ _)

def polarRun (p : Plan n) (q : V n) : Action n × ℕ :=
  let r := p.run q
  let s := polarPost r.1
  (s.1, r.2 + s.2)

def polarBound (s : ℕ) : ℕ :=
  s + (QueryBits.bound (rational 1 + s) + 2 + s + rational 1)

/-- Uniform overhead as a function of the actual cost of the single call. -/
theorem polarRun_cost (p : Plan n) (q : V n) :
    (polarRun p q).2 ≤ polarBound (p.run q).2 := by
  simp only [polarRun, polarBound]
  apply Nat.add_le_add_left
  unfold polarPost
  cases h : (p.run q).1.1 with
  | vertex x =>
    have s := vertex_size_le p q x h
    have c := (QueryBits.lt_cost_le 1 (p.run q).1.2).trans
      (QueryBits.bound_mono (Nat.add_le_add_left (show rational (p.run q).1.2 ≤
        (p.run q).2 by omega) (rational 1)))
    dsimp only
    split <;> dsimp only <;> omega
  | _ => dsimp only; omega

open Polynomial
noncomputable def polarPoly (f : Polynomial ℕ) : Polynomial ℕ :=
  f + (100 * (C (rational 1) + f + 3)^4 + 2 + f + C (rational 1))

/-- A single polynomial works across input lengths, plans and dimensions
whenever the optimizer itself comes with such a bound. -/
theorem polarRun_uniform (f : Polynomial ℕ) (L : ℕ) (p : Plan n) (q : V n)
    (h : (p.run q).2 ≤ f.eval L) : (polarRun p q).2 ≤ (polarPoly f).eval L := by
  apply (polarRun_cost p q).trans
  have k := QueryBits.bound_mono (Nat.add_le_add_left h (rational 1))
  simp only [polarPoly, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat]
  exact Nat.add_le_add h (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right k 2) h) _)

theorem polarRun_le (p : Plan n) (q : V n) :
    (polarRun p q).2 ≤ (polarPoly p.budget).eval (rationalVector q) :=
  polarRun_uniform _ _ _ _ (p.cost_le q)

inductive SeparationCode (n : ℕ)
  | direct (p : Plan n)
  | viaPolar (p : Plan n)

def SeparationCode.run (q : V n) : SeparationCode n → Action n × ℕ
  | .direct p => let a := p.run q; (a.1.1,a.2)
  | .viaPolar p => polarRun p q

noncomputable def SeparationCode.budget : SeparationCode n → Polynomial ℕ
  | .direct p => p.budget
  | .viaPolar p => polarPoly p.budget

structure PolynomialTimeSeparationSolver (S : Set (EuclideanSpace ℝ (Fin n))) where
  code : SeparationCode n
  correct : ∀ q, PolarSeparation S q (code.run q).1

theorem separation_solver_runtime_le {S : Set (EuclideanSpace ℝ (Fin n))}
    (solver : PolynomialTimeSeparationSolver S) (q : V n) :
    (solver.code.run q).2 ≤ solver.code.budget.eval (rationalVector q) := by
  cases solver.code with
  | direct p => exact p.cost_le q
  | viaPolar p => exact polarRun_le p q

def separationSolverOnPolarOfOptimizationSolver
    {P : Set (EuclideanSpace ℝ (Fin n))}
    (solver : PolynomialTimeOptimizationSolver P) :
    PolynomialTimeSeparationSolver (P*) where
  code := .viaPolar solver.program
  correct q := by
    simp only [SeparationCode.run, polarRun, Plan.run_correct]
    exact polarPost_correct (solver.correct q)

theorem nonempty_separation_solver_on_polar_of_optimization_solver
    {P : Set (EuclideanSpace ℝ (Fin n))}
    (solver : PolynomialTimeOptimizationSolver P) :
    Nonempty (PolynomialTimeSeparationSolver (P*)) := by
  exact ⟨separationSolverOnPolarOfOptimizationSolver solver⟩

/-- Claim 2: If Optimization can be solved in polynomial time on `P`, then Separation can be
solved in polynomial time on its polar `P*`. -/
theorem optimization_polynomial_time_implies_separation_polynomial_time_on_polar
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    Nonempty (PolynomialTimeOptimizationSolver P) →
      Nonempty (PolynomialTimeSeparationSolver (P*)) := by
  intro hopt
  rcases hopt with ⟨solver⟩
  exact ⟨separationSolverOnPolarOfOptimizationSolver solver⟩

/-- For nonempty compact inputs, the optimizer's other two outcomes are
impossible. The conversion leaves the executable code unchanged. -/
def attainingOptimizer {P : Set (Fin n → ℝ)} (hc : IsCompact P) (hne : P.Nonempty)
    (s : LinearOptimizationSolver P) : PolynomialTimeOptimizationSolver (Set.toEuclidean P) where
  program := s.program
  correct q := by
    have h := s.correct q
    rw [toEuclidean_eq_toLpImage]
    cases e : s.program.eval q <;> rw [e] at h
    case infeasible => exact (hne.ne_empty h).elim
    case unbounded =>
      have hcon : Continuous (fun x : Fin n → ℝ => realVec q ⬝ᵥ x) :=
        continuous_const.dotProduct continuous_id
      obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hne hcon.continuousOn
      obtain ⟨r,hr⟩ := exists_rat_gt (realVec q ⬝ᵥ z)
      obtain ⟨x,hx,hrx⟩ := h r
      exact (hr.not_ge (hrx.trans (hm hx))).elim
    case vertex x =>
      simp only [Optimizes] at h
      refine ⟨⟨realVec x, h.1, rfl⟩, ?_⟩
      rintro z ⟨a, ha, rfl⟩
      exact h.2 a ha
    all_goals contradiction

/-- Claim 2 on P, using the concrete solver interface of Theorem 7.26. -/
theorem separatePolar_of_compact {P : Set (Fin n → ℝ)} (hc : IsCompact P)
    (hne : P.Nonempty) (s : LinearOptimizationSolver P) (q : V n) :
    PolarSeparation ((Set.toEuclidean P)*) q (polarRun s.program q).1 :=
  (separationSolverOnPolarOfOptimizationSolver (attainingOptimizer hc hne s)).correct q

/-- The second use of Claim 2 in the textbook proof, followed by Corollary 3.50.
The same code separates P, with no cost incurred by changing the specification. -/
theorem separateBipolar {P : Set (Fin n → ℝ)} (hp : is_polyhedron P)
    (h0 : (0 : Fin n → ℝ) ∈ P)
    (s : PolynomialTimeOptimizationSolver ((Set.toEuclidean P)*)) (q : V n) :
    PolarSeparation (Set.toEuclidean P) q (polarRun s.program q).1 ∧
    (polarRun s.program q).2 ≤ polarBound (s.program.run q).2 := by
  have h : PolarSeparation ((Set.toEuclidean P)**) q (polarRun s.program q).1 :=
    (separationSolverOnPolarOfOptimizationSolver s).correct q
  rw [polyhedron_polar_polar_eq_self P hp h0] at h
  exact ⟨h, polarRun_cost _ _⟩

end Claim2
