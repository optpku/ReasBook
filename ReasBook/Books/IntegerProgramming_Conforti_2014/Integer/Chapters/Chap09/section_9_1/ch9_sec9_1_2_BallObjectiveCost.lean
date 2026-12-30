/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallObjectiveWrite

/-! The two branches have one output format. At an infeasible query
the cut separates the query from the entire feasible region. Otherwise
it retains every strictly improving positive triangular matrix. -/
namespace FlatnessBits.BallObjective
open Columns FlatnessSupport BallGain BallCut
open scoped Matrix
variable {m n : ℕ}
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open DescentPacket (wrap framed)
open VertexQuotient (literal constantQ divide divided)
open AxisVisit (each each_spec)
open InputAxis (height rows)
open AxisProduct (skip packet)
open MatrixCommit (copyBits copy_spec)
open AxisCost Polynomial
attribute [local irreducible] BallCut.routine AxisInner.testRows program SharpChoice.choose

def oracle := SharpChoice.choose AxisInner.testRows (drop.seq program) BallCut.routine

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Shape n) (a : Fin n → ℚ)

def answer := (result A b D a).getD (guide D)

theorem oracle_ok : oracle.Emits (packet A b D a) (encode (answer A b D a)) := by
  have h := SharpChoice.taken (AxisInner.tested_all A b D a)
    (chain (dropped _ _) (program_ok D a)) (BallCut.emitted A b D a)
  unfold answer
  cases he : result A b D a with
  | none =>
    rw [if_pos (decide_eq_true ((all_safe A b D a).mp he))] at h
    exact h
  | some p =>
    have hf : ¬ ∀ i, AxisInner.safe A b D a i := by rw [← all_safe,he]; simp
    rw [if_neg (by simpa using hf),he] at h
    exact h

def Keeps (p : Plane n) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :=
  score p X x ≤ (p.2.2 : ℝ)

theorem center :
    ((answer A b D a).2.2 : ℝ) ≤ score (answer A b D a)
      (D.map (Rat.castHom ℝ)) (fun j => (a j : ℝ)) := by
  unfold answer
  cases he : result A b D a with
  | none => exact (value D a).ge
  | some p =>
    obtain ⟨i,hi,rfl⟩ := BallCut.selected A b D a he
    exact (excluded A b D a i hi).le

theorem keep (hd : Lower D) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : Lower X) (hp : ∀ i, 0 < X i i)
    (hf : directAffineEuclideanBall X x ⊆ rational_matrix_polyhedron A b)
    (he : result A b D a = none → |(D.map (Rat.castHom ℝ)).det| < X.det) :
    Keeps (answer A b D a) X x := by
  unfold answer
  cases h : result A b D a with
  | none => exact (points D hd X x hx hp (he h)).le
  | some p =>
    obtain ⟨i,_,rfl⟩ := BallCut.selected A b D a h
    exact retained A b D a i X x hf

theorem measured : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ) (M : Shape d) (u : Fin d → ℚ),
    let x := packet U v M u
    let f := answer U v M u
    ∃ t, Trace oracle x (encode f) t ∧
      x.length + t ≤ p.eval (AxisInner.size U v M u) := by
  obtain ⟨p,hp⟩ := oracle.polynomial
  refine ⟨(X + p).comp (11 * X + 7),?_⟩
  intro r d U v M u x f
  obtain ⟨t,ht,hb⟩ := exact_steps (oracle_ok U v M u)
  refine ⟨t,ht,?_⟩
  rw [eval_comp]
  have e : (11 * X + 7 : Polynomial ℕ).eval (AxisInner.size U v M u) =
      11 * AxisInner.size U v M u + 7 := by simp
  rw [e]
  apply le_trans _ (evalMono (X + p) (BallCut.length U v M u))
  rw [eval_add,eval_X,hp]
  exact Nat.add_le_add le_rfl hb

end FlatnessBits.BallObjective
