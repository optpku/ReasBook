/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassScanPath

namespace FlatnessBits.IntegerTable.Passes
open scoped Matrix
open Conforti96 RationalSweep RationalAdjacent RationalOrthogonal
open Polynomial AxisCost RestoreSize
open Binary BitRoutine FieldOps
open SharpState (state)
open QueueCount (marks)
open RowDigit (combine)
open GraphJoin (together concat)
open DescentPacket (framed)
open FieldBranch (branch tagged selected)
open MatrixCommit (copyBits copy_spec)
open Forward (dec_ok)
open Columns
variable {n : ℕ}

open PrintedRun (interchange)
open PrintedTransition (nextWord)
open FieldOffset (query)
variable {q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

attribute [local irreducible] scanStep init allColumns IntegerTable.full
def scanBudget (g : BitRoutine) (l : ℕ) := (l+1)*g.fuel l

theorem scanPoly (g : BitRoutine) :
    ∃ p : Polynomial ℕ, ∀ l, p.eval l = scanBudget g l := by
  obtain ⟨p,hp⟩ := g.polynomial
  exact ⟨(X+1)*p,fun l => by rw [eval_mul,eval_add,eval_X,eval_one,hp]; rfl⟩

def locate (q : Polynomial ℕ) :=
  init.seq (Iterate.routine (scanStep q).code (scanBudget (scanStep q)) (scanPoly _))

theorem locate_ok (hq : Rows.Fits q) :
    (locate q).Emits S (nextWord B x V (pick B V)) := by
  obtain ⟨t,ht,y,hy,hw,h⟩ := scan_path B V x hq (n - 1) 0 rfl
  rw [remaining,List.drop_zero] at h
  have hl : t ≤ (tape (n - 1) 0 S).length := by rw [tape_len]; omega
  obtain ⟨a,he,ha⟩ := RowLoop.price h hw
  obtain ⟨u,hu,hb⟩ := hy (.last he)
  refine chain (init_ok B V x) (Iterate.emits _ (scanPoly _) hu ?_)
  rw [scanBudget,add_mul,one_mul]
  exact hb.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hl) ha)

def transition (p q : Polynomial ℕ) := (allColumns p q).seq (locate q)

theorem transition_ok {p : Polynomial ℕ} (hp : Enough p) (hq : Rows.Fits q)
    (hv : IsUnit V.det) : (transition p q).Emits S
      (nextWord B x (sweep B V n) (pick B (sweep B V n))) :=
  chain (sweep_ok B V x hp hq hv) (locate_ok B _ x hq)

theorem history {p : Polynomial ℕ} (hp : Enough p) (hq : Rows.Fits q) :
    Performs B x (transition p q) := by
  intro k _
  exact transition_ok B _ x hp hq (PrintedHistory.unit B 1 (by simp) k)

theorem both : UniformEllipsoidFlatness ∧ UniformPolytopeFlatness := by
  obtain ⟨p,hp⟩ := enough
  obtain ⟨q,hq⟩ := Rows.fits
  exact of_iteration (g := transition p q) (fun D a => history D a hp hq)

theorem theorem_9_7_2 : UniformPolytopeFlatness := both.2

theorem remark_9_9 : UniformEllipsoidFlatness := both.1

end FlatnessBits.IntegerTable.Passes
