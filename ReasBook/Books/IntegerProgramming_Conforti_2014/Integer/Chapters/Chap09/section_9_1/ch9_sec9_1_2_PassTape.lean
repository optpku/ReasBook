/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassBounds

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


def tape (j k : ℕ) (s : Bits) := frame (marks j) ++ (frame (marks k) ++ s)

def Enough (p : Polynomial ℕ) : Prop :=
  ∀ {d : ℕ} (B : RationalBasis d) (V : Change d) (x : Fin d → ℚ), IsUnit V.det →
    ∀ l, (state V B.basisMatrix x).length ≤ l →
      ∃ b, Prefix B V b ∧ ∀ U : Change d, matrixSize U ≤ b →
        ∀ i j : ℕ, i ≤ d → j ≤ d →
          (tape i j (state U B.basisMatrix x)).length ≤ p.eval l

theorem tape_len (j k : ℕ) (s : Bits) :
    (tape j k s).length = 2*j+1 + (2*k+1 + s.length) := by
  simp only [tape,List.length_append,SystemFrames.frame_length,marks,List.length_replicate]

theorem enough : ∃ p, Enough p := by
  obtain ⟨p,hp⟩ := prefix_bound
  refine ⟨16*p+5*X+2,?_⟩
  intro d B V x hv l hl
  have hd : d ≤ l := by rw [SharpState.size] at hl; omega
  have hm : B.encodingSize ≤ (system B.basisMatrix x).length :=
    (Nat.le_add_right _ _).trans (size_bounds B.basisMatrix x).1
  have ht : B.encodingSize + matrixSize V ≤ l := by rw [SharpState.size] at hl; omega
  refine ⟨_,hp B V hv,?_⟩
  intro U hu i j hi hj
  have h := hu.trans (evalMono p ht)
  rw [tape_len,SharpState.size]
  rw [SharpState.size] at hl
  simp only [eval_add,eval_mul,eval_ofNat,eval_X]
  omega

def budget (p : Polynomial ℕ) (g : BitRoutine) (l : ℕ) := (l+1)*g.fuel (p.eval l)
theorem poly (p : Polynomial ℕ) (g : BitRoutine) :
    ∃ q : Polynomial ℕ, ∀ l, q.eval l = budget p g l := by
  obtain ⟨q,hq⟩ := g.polynomial
  exact ⟨(X+1)*q.comp p,fun l => by rw [eval_mul,eval_add,eval_X,eval_one,eval_comp,hq]; rfl⟩

def runLoop (p : Polynomial ℕ) (g : BitRoutine) :=
  Iterate.routine g.code (budget p g) (poly p g)

theorem loop_ok {p : Polynomial ℕ} {g : BitRoutine} {s y z : Bits} {k : ℕ}
    (h : RowLoop.Path g (p.eval s.length) k s y)
    (hk : k ≤ s.length) (hl : y.length ≤ p.eval s.length)
    (hz : g.Emits y (false :: z)) : (runLoop p g).Emits s z := by
  obtain ⟨u,he,hu⟩ := RowLoop.price hz hl
  obtain ⟨t,ht,hb⟩ := h (.last he)
  apply Iterate.emits g.code (poly p g) ht
  rw [budget,add_mul,one_mul]
  exact hb.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hk) hu)

end FlatnessBits.IntegerTable.Passes
