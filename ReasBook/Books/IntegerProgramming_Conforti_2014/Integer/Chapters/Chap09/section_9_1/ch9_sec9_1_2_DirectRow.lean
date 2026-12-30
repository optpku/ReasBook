/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SeekRow

/-! Read one row with a single finite program. The dimension fixes the
program, while the number of rows and the target address are data. -/
namespace FlatnessBits.DirectRow
open SeekRow Stream Polynomial
open ProgramChain (Steps step stop join)
variable {n m : ℕ}

theorem skipList (qs : List ℚ) (j : ℕ) (hj : j + qs.length = n) (tail r : Bits) :
    Steps (code n) ⟨addr j,qs.flatMap rational ++ tail,r,[]⟩
      ⟨addr n,tail,r,[]⟩ (qs.flatMap rational).length := by
  induction qs generalizing j with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hj
    subst j
    exact stop
  | cons q qs ih =>
    rw [List.length_cons] at hj
    rw [List.flatMap_cons,List.append_assoc,List.length_append]
    exact join (field n (j:=j) (by omega) q _ r) (ih (j+1) (by omega))

theorem before (xs : List (Fin n → ℚ)) (tail : Bits) :
    Steps (code n) ⟨addr n,xs.flatMap rationals ++ tail,List.replicate xs.length true,[]⟩
      ⟨(pre n).length,tail,[],[]⟩ (xs.length+(xs.flatMap rationals).length+1) := by
  induction xs with
  | nil =>
    rw [size]
    exact step (loop_fetch n) rfl stop
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.flatMap_cons,List.append_assoc,
      List.length_append,show xs.length+1+((rationals x).length+(xs.flatMap rationals).length)+1 =
        (rationals x).length+(xs.length+(xs.flatMap rationals).length+1)+1 by omega]
    refine step (loop_fetch n) rfl ?_
    exact join (skipList (List.ofFn x) 0 (by simp : 0+(List.ofFn x).length = n) _ _) ih

theorem copies (v : Fin n → ℚ) : Reads (block n) (rationals v) (rationals v) := by
  have h (q : ℚ) : Reads copyQ (rational q) (rational q) :=
    (copy_bit _).seq ((copy_nat _).seq (copy_nat _))
  simpa only [List.length_ofFn] using mapReads h (List.ofFn v)

theorem finish (v : Fin n → ℚ) (tail : Bits) :
    execute (code n) (1+(rationals v).length+(rationals v).length)
      ⟨(pre n).length,rationals v ++ tail,[],[]⟩ =
      some (rationals v,1+(rationals v).length+(rationals v).length) := by
  have h := copies v (pre n) [.halt] tail [] (rationals v) 1 1
  apply h
  have halt (p : Program) : execute (p ++ [.halt]) 1 (state p.length tail (rationals v)) =
      some (rationals v,1) := by
    simp [state,execute,advance]
  rw [← List.length_append,List.nil_append]
  exact halt _

def ticks (m : ℕ) (xs : List (Fin n → ℚ)) (v : Fin n → ℚ) :=
  1+(rationals v).length+(rationals v).length +
    (xs.length+(xs.flatMap rationals).length+1) + ((natural m).length+(natural n).length) +
    (3*xs.length+1)

theorem execution (m : ℕ) (xs : List (Fin n → ℚ)) (v : Fin n → ℚ) (tail : Bits) :
    run (code n) (RowAccess.indexed xs.length (natural m ++ natural n ++
      (xs.flatMap rationals ++ (rationals v ++ tail)))) (ticks m xs v) =
      some (rationals v,ticks m xs v) := by
  have h := load n xs.length (natural m ++ natural n ++
    (xs.flatMap rationals ++ (rationals v ++ tail))) []
  rw [List.append_nil] at h
  exact h (headers n m _ _ (before xs _ (finish v tail)))

def routine (n : ℕ) : BitRoutine :=
  ⟨code n,fun x ↦ 2*x+1,⟨2*X+1,fun x ↦ by simp⟩⟩

theorem emits (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    (routine n).Emits (RowAccess.indexed i.val (system A b)) (rationals (A i)) := by
  let rows := List.ofFn (fun k ↦ A k)
  have hi : i.val < rows.length := by simpa [rows] using i.isLt
  have e := List.take_append_drop i.val rows
  rw [List.drop_eq_getElem_cons hi,show rows[i.val] = A i from List.getElem_ofFn _] at e
  have hk : (rows.take i.val).length = i.val := by rw [List.length_take,min_eq_left hi.le]
  change (routine n).Emits (RowAccess.indexed i.val
    (natural m ++ natural n ++ rows.flatMap rationals ++ rationals b)) _
  rw [← e,List.flatMap_append,List.flatMap_cons,List.append_assoc,List.append_assoc,
    List.append_assoc]
  have ht := execution m (rows.take i.val) (A i)
    ((rows.drop (i.val+1)).flatMap rationals ++ rationals b)
  rw [hk] at ht
  simp only [List.append_assoc] at ht ⊢
  refine ⟨_,run_mono ht ?_⟩
  simp only [routine,ticks,RowAccess.indexed,List.length_append,SignedSum.frame_size,
    List.length_replicate,hk]
  omega

theorem bounded (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    ∃ t, RoutedValues.compute (routine n) (RowAccess.indexed i.val (system A b)) =
      some (rationals (A i),t) ∧ t ≤ 6*(system A b).length+3 := by
  obtain ⟨t,ht,_,hb⟩ := BitRoutine.measured (emits A b i)
  refine ⟨t,ht,hb.trans ?_⟩
  change 2*(RowAccess.indexed i.val (system A b)).length+1 ≤ _
  have := RowAccess.indexed_length A b i
  omega

end FlatnessBits.DirectRow
