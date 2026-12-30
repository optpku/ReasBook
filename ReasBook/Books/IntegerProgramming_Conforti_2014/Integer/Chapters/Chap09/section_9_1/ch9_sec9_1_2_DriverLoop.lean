/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverPath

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

open Polynomial FlatnessSupport UpdateSize
open Rounded (places path pointWidth widthPoly width_eval)
open UpdateCode (packetCap)
attribute [local irreducible] body candidate

def capacity (l : ℕ) := 2*l + 1 + packetCap (2 * pointWidth l (precision l l l) + 4)
def budget (l : ℕ) := (l + 1) * body.fuel (room l (capacity l))

theorem capacity_poly : ∃ p : Polynomial ℕ, ∀ l, p.eval l = capacity l := by
  refine ⟨2*X + 1 + packetCap (2 * widthPoly + 4),?_⟩
  intro l
  simp only [capacity, packetCap, eval_mul, eval_add, eval_one, eval_X, eval_ofNat, width_eval]

theorem budget_poly : ∃ p : Polynomial ℕ, ∀ l, p.eval l = budget l := by
  obtain ⟨u,hu⟩ := capacity_poly
  obtain ⟨f,hf⟩ := candidate.polynomial
  obtain ⟨a,ha⟩ := body.polynomial
  let w := 2*X + 1 + (2*(2*X + 1 + u) + 1) + X * (2 * f.comp u + 1)
  refine ⟨(X + 1) * a.comp w,?_⟩
  intro l
  simp only [w, eval_mul, eval_add, eval_one, eval_X, eval_ofNat, eval_comp, hu, hf, ha,
    budget, room, itemCap]

def loop := Iterate.routine body.code budget budget_poly

variable (h j : ℕ) (acc : Bits)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

local notation "G" => tape h j acc A b S

theorem loop_ok (hj : j ≤ (G).length) (hp : places (dim n) h ≤ (G).length)
    (hv : ∀ T ∈ states h (normalAt A b) (j + 1) S, (view A b T).length ≤ capacity (G).length)
    (ha : acc.length + j * itemCap (capacity (G).length) ≤ (G).length * itemCap (capacity (G).length)) :
    loop.Emits G (acc ++ (path h (normalAt A b) j S).flatMap item) := by
  obtain ⟨y,ht,hl,hd⟩ := run_path h j acc A b S hj hp hv ha
  obtain ⟨k,he,hk⟩ := RowLoop.price hd hl
  obtain ⟨t,hs,hb⟩ := ht (.last he)
  apply Iterate.emits body.code budget_poly hs
  rw [budget, add_mul, one_mul]
  exact hb.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hj) hk)

end FlatnessBits.Driver
