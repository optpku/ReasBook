/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Explicit.Theorem

/-! Output serialization is lossless. This left inverse is an independent
check on the format. It is not invoked to solve the input system. -/
namespace Explicit722
open EllipsoidCut EllipsoidCut.Grid
variable {m n : ℕ}

def readNat (l : List Bool) : ℕ × List Bool :=
  let d := (l.takeWhile id).length
  let w := l.drop (d+1)
  (Nat.ofBits (fun i : Fin d => w[i.val]?.getD false), w.drop d)

lemma read_field (x : ℕ) (rest : List Bool) : readNat (field x ++ rest) = (x,rest) := by
  let digits := List.ofFn (fun i : Fin x.size => x.testBit i.val)
  have len : digits.length = x.size := List.length_ofFn
  have h : ((field x ++ rest).takeWhile id).length = x.size := by
    simp [field,List.append_assoc]
  have e : (field x ++ rest).drop (x.size+1) = digits ++ rest := by
    have hr : (List.replicate x.size true ++ [false]).length = x.size+1 := by simp
    have eq : field x ++ rest = (List.replicate x.size true ++ [false]) ++ (digits ++ rest) := by
      simp [field,digits,List.append_assoc]
    rw [eq,← hr,List.drop_left]
  have f : (fun i : Fin x.size => (digits ++ rest)[i.val]?.getD false) =
      fun i : Fin x.size => x.testBit i.val := by
    funext i
    have hi : i.val < digits.length := len.symm ▸ i.isLt
    simp [List.getElem?_append_left hi,digits,i.isLt]
  unfold readNat
  rw [h]
  simp only [e]
  apply Prod.ext
  · exact (congrArg Nat.ofBits f).trans ((Nat.ofBits_testBit x x.size).trans
      (Nat.mod_eq_of_lt (Nat.size_le.mp le_rfl)))
  · exact (show (digits ++ rest).drop x.size = rest by rw [← len,List.drop_left])

def readPair : List Bool → ℚ × List Bool
  | [] => (0,[])
  | sign :: l =>
    let a := readNat l
    let b := readNat a.2
    (Rat.divInt (if sign then -(a.1:ℤ) else (a.1:ℤ)) b.1,b.2)

lemma read_pair (q : ℚ) (rest : List Bool) : readPair (pair q ++ rest) = (q,rest) := by
  simp only [pair,List.cons_append,List.append_assoc,readPair,read_field,decide_eq_true_eq]
  rw [show (if q.num < 0 then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) = q.num by
    split <;> omega, Rat.num_divInt_den]

def readBlock : (n : ℕ) → List Bool → Vec n × List Bool
  | 0,l => (0,l)
  | k+1,l =>
    let a := readPair l
    let b := readBlock k a.2
    (Fin.cons a.1 b.1,b.2)

lemma read_block (v : Vec n) (rest : List Bool) : readBlock n (block v ++ rest) = (v,rest) := by
  induction n with
  | zero => simp [block,readBlock,Subsingleton.elim v 0]
  | succ k ih =>
    have e : block v = pair (v 0) ++ block (fun j : Fin k => v j.succ) := by
      simp [block,List.ofFn_succ]
    rw [e,List.append_assoc,readBlock,read_pair]
    simp only [ih]
    congr 1
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp

def decode (n : ℕ) : List Bool → Option (Vec n)
  | true :: l => some (readBlock n l).1
  | _ => none

theorem decoded (v : Option (Vector ℚ n)) : decode n (packet v) = view v := by
  cases v with
  | none => rfl
  | some v =>
    have h := read_block v.get []
    rw [List.append_nil] at h
    simp only [packet,decode,h,view,Option.map]

theorem execute_decode (c : Config) (u : Rows m n) :
    decode n (execute c u).message = (execute c u).answer.1 := decoded _

end Explicit722
