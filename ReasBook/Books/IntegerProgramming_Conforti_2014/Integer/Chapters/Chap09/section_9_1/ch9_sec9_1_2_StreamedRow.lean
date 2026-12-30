/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectFields

namespace FlatnessBits.StreamedRow
open Conforti96.RationalOrthogonal FieldReader
variable {n : ℕ}

def take (xs : Bits) (h : DirectFields.Starts xs) := (DirectFields.read xs h).get (by
  obtain ⟨q,tail,rfl⟩ := h
  rw [DirectFields.execution q tail]
  rfl)

theorem take_spec (q : ℚ) (tail : Bits) (h : DirectFields.Starts (rational q ++ tail)) :
    take (rational q ++ tail) h = (data q,tail,cost q.num q.den) :=
  Option.get_of_eq_some _ (DirectFields.execution q tail h)

def Starts (n : ℕ) (xs : Bits) : Prop := ∃ (v : Vec n) (tail : Bits), xs = rationals v ++ tail

theorem split (v : Vec (n+1)) (tail : Bits) :
    rationals v ++ tail = rational (v 0) ++ (rationals (Fin.tail v) ++ tail) := by
  rw [rationals,List.ofFn_succ,List.flatMap_cons,List.append_assoc]
  rfl

theorem first {xs : Bits} (h : Starts (n+1) xs) : DirectFields.Starts xs := by
  obtain ⟨v,tail,rfl⟩ := h
  exact ⟨v 0,_,split v tail⟩

theorem rest {xs : Bits} (h : Starts (n+1) xs) :
    Starts n (take xs (first h)).2.1 := by
  obtain ⟨v,tail,rfl⟩ := h
  simp only [split v tail,take_spec]
  exact ⟨Fin.tail v,tail,rfl⟩

def row : (n : ℕ) → (xs : Bits) → Starts n xs → (Fin n → WordReduce.Fields) × Bits × ℕ
  | 0,xs,_ => (Fin.elim0,xs,0)
  | n+1,xs,h =>
    let z := take xs (first h)
    let r := row n z.2.1 (rest h)
    (Fin.cons z.1 r.1,r.2.1,z.2.2+r.2.2)

theorem exact (v : Vec n) (tail : Bits) :
    ∀ h : Starts n (rationals v ++ tail),
    row n (rationals v ++ tail) h = (fun i ↦ data (v i),tail,rowCost v) := by
  induction n with
  | zero =>
    intro h
    have e : (Fin.elim0 : Fin 0 → WordReduce.Fields) = fun i ↦ data (v i) :=
      Subsingleton.elim _ _
    simp [row,e,rationals,rowCost]
  | succ n ih =>
    rw [split]
    intro h
    have e : Fin.cons (data (v 0)) (fun i ↦ data (Fin.tail v i)) =
        fun i ↦ data (v i) := Fin.cons_self_tail (fun i ↦ data (v i))
    have c : rowCost v = cost (v 0).num (v 0).den + rowCost (Fin.tail v) :=
      Fin.sum_univ_succ _
    simp only [row,take_spec,ih (Fin.tail v),e,c]

end FlatnessBits.StreamedRow
