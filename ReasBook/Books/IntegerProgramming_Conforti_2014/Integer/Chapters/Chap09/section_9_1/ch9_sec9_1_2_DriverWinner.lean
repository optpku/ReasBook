/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverFold

namespace FlatnessBits.Driver
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open BallSpace BallGain BallBox Central
open UpdateSize (numbering)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose RowArithmetic.mul RowArithmetic.sub
  RowDigit.add FieldOffset.cell FieldOffset.offset AxisVisit.each BallObjective.oracle
  UpdateCode.writeState

variable {m n : ℕ}

open FieldBranch (selected tagged branch)
attribute [local irreducible] DriverProduct.routine AxisInner.testRows TrialBits.le
  BallObjective.diagCode GaugeProduct.difference

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)


open AxisCost Polynomial FlatnessSupport
attribute [local irreducible] program pick question initialCode
def preparePool := RowDigit.combine (initView.seq question) program
def winner := preparePool.seq (pick.seq FieldOps.drop)
def winningSystem := system (mat (Rounded.chosen A b)) (vec (Rounded.chosen A b))

theorem pool_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    preparePool.Emits (system A b) (pool A b 0 (Rounded.points A b (inputBits A b))) := by
  have h : initView.Emits (system A b) (view A b (seed A b)) :=
    concat (chain (copy_spec _) (framed _)) (initial_ok A b hc)
  have hq : (initView.seq question).Emits (system A b) (Central.input A b 0) :=
    chain h (question_ok A b (seed A b))
  exact concat (chain hq (framed _)) (program_ok A b hc)

theorem winner_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    winner.Emits (system A b) (winningSystem A b) := by
  have h : pick.Emits (pool A b 0 (Rounded.points A b (inputBits A b)))
      (Central.input A b (Rounded.chosen A b)) := pick_ok A b 0 _
  exact chain (pool_ok A b hc) (chain h (dropped _ _))

attribute [local irreducible] winner

theorem winner_cost : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    Wins U v (Rounded.chosen U v) ∧ IsUnit (mat (Rounded.chosen U v)).det ∧
    ∃ t, Trace winner (system U v) (winningSystem U v) t ∧
      (system U v).length + t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨a,ha⟩ := winner.polynomial
  refine ⟨(X + a).comp (7 * X + 2),?_⟩
  intro r d U v hi hc
  obtain ⟨z,hz,hw⟩ := Rounded.wins_at U v hi hc _ (enough U v)
  obtain ⟨t,ht,hb⟩ := exact_steps (winner_ok U v hc)
  refine ⟨transfer U v z _ hw (monotone U v _ _ _ (Or.inr hz)),Rounded.regular U v hi hc,t,ht,?_⟩
  have hn := DirectionCharge.dimension U v hc
  have hs : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have hl : (system U v).length ≤ 7 * rational_linear_system_encoding_size U v + 2 := by
    have := (size_bounds U v).2
    omega
  have he (l : ℕ) : (7 * X + 2 : Polynomial ℕ).eval l = 7 * l + 2 := by simp
  rw [eval_comp, he]
  apply le_trans _ (evalMono (X + a) hl)
  rw [eval_add, eval_X, ha]
  exact Nat.add_le_add le_rfl hb

end FlatnessBits.Driver
