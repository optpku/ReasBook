/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverView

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

attribute [local irreducible] rowStart position testUpper

def access (f g : BitRoutine) := (together (f.seq ChildRestore.strip) g).seq offset

theorem read {f g : BitRoutine} {s : Bits} (S : State (Index n)) (i : Fin n) (j : Option (Fin n))
    (hf : f.Emits s (integer (addressOf i j).val)) (hg : g.Emits s (base S)) :
    (access f g).Emits s (rational (S.2 (i,j))) := by
  have h := SystemOffsets.rhs (UpdateCode.mat (numbering n) S)
    (S.2 ∘ numbering n) (addressOf i j)
  rw [Function.comp_apply, addressOf, Equiv.apply_symm_apply] at h
  exact chain (concat (chain hf (CutFraction.unsigned _)) hg) h

def coord := access rowStart (FieldOps.drop.seq FieldOps.drop)
def lookup := access position (FieldOps.drop.seq (FieldOps.drop.seq FieldOps.drop))
def lower := SharpChoice.choose testUpper (literal 0) lookup

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

theorem coord_ok (i : Fin n) :
    coord.Emits (natural i.val ++ V) (rational (vec S.2 i)) :=
  read S i none (rowStart_ok A b S i) (chain (skip _ _) (dropped _ _))

theorem lower_ok (i j : Fin n) :
    lower.Emits (query j.val i.val V) (rational (mat S.2 i j)) := by
  have h := read S i (some j) (position_ok A b S i j)
    (chain (skip _ _) (chain (skip _ _) (dropped _ _)))
  have ht := SharpChoice.taken (upper_ok i j V) (constantQ 0 _) h
  by_cases hij : i < j <;> simpa [lower,mat,hij] using ht

end FlatnessBits.Driver
