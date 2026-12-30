/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowArithmetic

namespace FlatnessBits.ScaledInequality
open Binary BitRoutine RowArithmetic
variable {n : ℕ} {x : Bits}

def factor (v : Fin n → ℚ) (i j : Fin n) : ℤ :=
  if i = j then (v j).num else ((v j).den : ℤ)

def entry (v : Fin n → ℚ) (i : Fin n) : ℤ := ∏ j, factor v i j

def scale (v : Fin n → ℚ) : ℚ := ∏ j, ((v j).den : ℚ)

theorem positive (v : Fin n → ℚ) : 0 < scale v := by
  exact Finset.prod_pos (fun i _ => by exact_mod_cast (v i).den_pos)

theorem same (v : Fin n → ℚ) (i : Fin n) : (entry v i : ℚ) = scale v * v i := by
  unfold entry scale
  rw [Int.cast_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ((v j).den : ℚ)) (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, (factor v i j : ℚ)) =
      ∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [factor,Ne.symm (Finset.mem_erase.mp hj).1]
  have e := (div_eq_iff (by positivity : ((v i).den : ℚ) ≠ 0)).mp (Rat.num_div_den (v i))
  rw [h,show factor v i i = (v i).num by simp [factor],e]
  ring

def product (a : Fin n → BitRoutine) : List (Fin n) → BitRoutine
  | [] => constInt 1
  | j :: js => mul (a j) (product a js)

theorem multiplied_all (a : Fin n → BitRoutine) (z : Fin n → ℤ)
    (h : ∀ j, (a j).Emits x (integer (z j))) (js : List (Fin n)) :
    (product a js).Emits x (integer ((js.map z).prod)) := by
  induction js with
  | nil => exact constant _ _
  | cons j js ih =>
    rw [List.map_cons,List.prod_cons]
    exact multiplied (h j) ih

def cell (a : Fin n → BitRoutine) (i : Fin n) :=
  product (fun j => (a j).seq (if i = j then num else den)) (List.finRange n)

theorem emitted (a : Fin n → BitRoutine) (v : Fin n → ℚ)
    (h : ∀ j, (a j).Emits x (rational (v j))) (i : Fin n) :
    (cell a i).Emits x (integer (entry v i)) := by
  rw [entry,Fin.prod_univ_def]
  apply multiplied_all
  intro j
  unfold factor
  split
  · exact chain (h j) (numerator _)
  · exact chain (h j) (denominator _)

def fields (z : Fin n → ℤ) := (List.ofFn (fun i => integer (z i))).flatMap frame

def write (a : Fin n → BitRoutine) :=
  gather (fun i => (cell a i).seq (DescentPacket.wrap false)) (List.finRange n)

theorem written (a : Fin n → BitRoutine) (v : Fin n → ℚ)
    (h : ∀ j, (a j).Emits x (rational (v j))) :
    (write a).Emits x (fields (entry v)) := by
  rw [fields,List.ofFn_eq_map,List.flatMap_map]
  exact gathered _ _ _ (fun i => chain (emitted a v h i) (DescentPacket.framed _))

end FlatnessBits.ScaledInequality
