/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowProduct

namespace FlatnessBits.RowCombine
open Binary IntegerRows ScaledInequality IntegerElim RowArithmetic
open GraphJoin FieldOps FieldBranch BitRoutine
open DescentPacket (wrap framed)
variable {n : ℕ}

def atField (j : Fin n) :=
  (AttachWord.routine (frame (RowNumbers.marks j.val))).seq RecordAt.routine

theorem got (v : Fin n → ℤ) (j : Fin n) :
    (atField j).Emits (fields v) (integer (v j)) :=
  chain (AttachWord.emits _ _) (RowAccess.select j (fun i => integer (v i)))

def encode (a : Fin n → BitRoutine) :=
  (gather (fun i => (a i).seq (wrap false)) (List.finRange n)).seq (wrap false)

theorem encoded {x : Bits} (v : Fin n → ℤ) {a : Fin n → BitRoutine}
    (h : ∀ i, (a i).Emits x (integer (v i))) :
    (encode a).Emits x (frame (fields v)) := by
  rw [fields,List.ofFn_eq_map,List.flatMap_map]
  exact chain (gathered _ _ _ (fun i => chain (h i) (framed _))) (framed _)

def left (i : Fin n) := peek.seq (atField i)
def right (i : Fin n) := drop.seq (atField i)

def pair (n : ℕ) :=
  let j := (Fin.last n).succ
  encode (fun i : Fin (n+1) =>
    sub (mul (left j) (right i.castSucc)) (mul (right j) (left i.castSucc)))

theorem paired (r u : Row (n+1)) :
    (pair n).Emits (frame (fields r) ++ fields u) (frame (fields (combine r u))) := by
  have hl (i) := chain (peeked (fields r) (fields u)) (got r i)
  have hr (i) := chain (dropped (fields r) (fields u)) (got u i)
  apply encoded
  intro i
  exact subtracted (multiplied (hl _) (hr _)) (multiplied (hr _) (hl _))

def single (n : ℕ) := encode (fun i : Fin (n+1) => atField i.castSucc)

theorem lowered (r : Row (n+1)) :
    (single n).Emits (fields r) (frame (fields (lower r))) :=
  encoded _ (fun i => got r i.castSucc)

end FlatnessBits.RowCombine
