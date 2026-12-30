/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutTrace

namespace FlatnessBits.CutCoefficients
open Binary BitRoutine GraphJoin FieldOps RowArithmetic CutStep CutTrace
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)
open FieldBranch (branch selected)
attribute [local irreducible] body EndSigned.neg
variable {u v : BitRoutine} {s : Bits} {x y : ℤ}

theorem ran (a b : ℕ) :
    machine.Emits (state a b 1 0 0 1) (answer (Nat.gcdA a b) (Nat.gcdB a b)) := by
  let l := (state a b 1 0 0 1).length
  have he : l = 4*(a.size+b.size+1+0+0+1)+30 := length _ _ _ _ _ _
  have ha : a.size ≤ l := by omega
  have hb : b.size ≤ l := by omega
  have h₁ : (1 : ℤ).natAbs.size ≤ radius l 0 := by change 1 ≤ l+0*(l+1); omega
  have h₀ : (0 : ℤ).natAbs.size ≤ radius l 0 := Nat.zero_le _
  have hn := GcdRounds.bound b a
  obtain ⟨t,ht,hb'⟩ := CutTrace.trace ha hb h₁ h₀ h₀ h₁ (by omega)
  exact Iterate.emits body.code poly ht (hb'.trans (Nat.mul_le_mul_right _
    (show GcdRounds.rounds b a + 1 ≤ 2*l+1 by omega)))

def start (u v : BitRoutine) : Fin 6 → BitRoutine :=
  ![u.seq EndSigned.absCode,v.seq EndSigned.absCode,constInt 1,constInt 0,constInt 0,constInt 1]

def routine (u v : BitRoutine) :=
  (gather (fun i => ((start u v) i).seq (wrap false)) (List.finRange 6)).seq machine

theorem computed (hu : u.Emits s (integer x)) (hv : v.Emits s (integer y)) :
    (routine u v).Emits s (answer (Nat.gcdA x.natAbs y.natAbs) (Nat.gcdB x.natAbs y.natAbs)) := by
  have h (i : Fin 6) : (start u v i).Emits s (integer (row x.natAbs y.natAbs 1 0 0 1 i)) := by
    fin_cases i
    · exact chain hu (EndSigned.magnitude _)
    · exact chain hv (EndSigned.magnitude _)
    · exact constant 1 _
    · exact constant 0 _
    · exact constant 0 _
    · exact constant 1 _
  refine chain ?_ (ran _ _)
  rw [state,ScaledInequality.fields,List.ofFn_eq_map,List.flatMap_map]
  exact gathered _ _ _ (fun i => chain (h i) (framed _))

def signed (u v : BitRoutine) :=
  (together (u.seq ChildRestore.flag) v).seq (branch copyBits (EndSigned.neg copyBits))

theorem sign (hu : u.Emits s (integer x)) (hv : v.Emits s (integer y)) :
    (signed u v).Emits s (integer (if decide (x < 0) then -y else y)) := by
  refine chain (concat (chain hu (RowFilter.sign_bit _)) hv) ?_
  cases decide (x < 0)
  · exact selected _ _ false (copy_spec _)
  · exact selected _ _ true (EndSigned.negated (copy_spec _))

def left (u v : BitRoutine) := signed u ((routine u v).seq peek)
def right (u v : BitRoutine) := signed v ((routine u v).seq drop)

theorem coeffA (hu : u.Emits s (integer x)) (hv : v.Emits s (integer y)) :
    (left u v).Emits s (integer (Int.gcdA x y)) := by
  rw [← PairWords.coeff_left]
  exact sign hu (chain (computed hu hv) (peeked _ _))

theorem coeffB (hu : u.Emits s (integer x)) (hv : v.Emits s (integer y)) :
    (right u v).Emits s (integer (Int.gcdB x y)) := by
  rw [← PairWords.coeff_right]
  exact sign hv (chain (computed hu hv) (dropped _ _))

end FlatnessBits.CutCoefficients
