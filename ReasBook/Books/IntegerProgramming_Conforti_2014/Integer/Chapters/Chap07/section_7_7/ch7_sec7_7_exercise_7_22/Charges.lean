/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Family

/-! Costed rational instructions for Exercise 7.22. We build the list of
increments once and take one dot product with ones. This gives linear
growth of the accumulator width in the number of edges, including when
the denominators of different increments are relatively prime. -/
namespace Mix722.Machine
open EncodingSize EllipsoidCut.Grid
variable {n : ℕ} (b : Fin n → ℚ) (y : Fin (n+1) → ℚ)

def size := rationalVector b + rationalVector y

lemma n_le : n ≤ size b y := by
  apply le_trans _ (Nat.le_add_right _ _)
  calc
    n = ∑ _ : Fin n, 1 := by simp
    _ ≤ rationalVector b := Finset.sum_le_sum fun i _ => by rw [rational_eq]; omega

def unitBits (L : ℕ) := 1000*(L+1)
def sumBits (L : ℕ) := 2*((L+1)*unitBits L + (L+1)*3)+3
def wide (L : ℕ) := 100*(sumBits L + unitBits L + 1)

def frac (i : Fin n) := (Cell.read (b i)).sub (Cell.read (b i)).fl
def shift (i : Fin n) := (Cell.read (y i.succ)).sub (Cell.read (b i)).fl
def inc (i j : Fin n) := ((frac b j).sub (frac b i)).mul (shift b y j)
def first (i : Fin n) := (Cell.read (y 0)).add ((frac b i).mul (shift b y i))

@[simp] lemma frac_val (i : Fin n) : (frac b i).val = f b i := by
  simp only [frac,Cell.sub_val,Cell.fl_val,Cell.read,f,Int.fract]

@[simp] lemma shift_val (i : Fin n) : (shift b y i).val = z b y i := by
  simp only [shift,Cell.sub_val,Cell.fl_val,Cell.read,z]

@[simp] lemma first_val (i : Fin n) : (first b y i).val = entry b y i := by
  simp only [first,Cell.add_val,Cell.mul_val,frac_val,shift_val,entry,Cell.read]

lemma read_b (i : Fin n) : (Cell.read (b i)).Safe (size b y) :=
  Cell.read_safe ((coord_bits b i).trans (Nat.le_add_right _ _))

lemma read_y (i : Fin (n+1)) : (Cell.read (y i)).Safe (size b y) :=
  Cell.read_safe ((coord_bits y i).trans (Nat.le_add_left _ _))

lemma frac_safe (i : Fin n) : (frac b i).Safe (8*size b y+31) :=
  ((read_b b y i).sub (read_b b y i).fl).weaken (by omega)

lemma shift_safe (i : Fin n) : (shift b y i).Safe (8*size b y+31) :=
  ((read_y b y i.succ).sub (read_b b y i).fl).weaken (by omega)

lemma inc_safe (i j : Fin n) : (inc b y i j).Safe (unitBits (size b y)) :=
  (((frac_safe b y j).sub (frac_safe b y i)).mul (shift_safe b y j)).weaken
    (by unfold unitBits; omega)

lemma first_safe (i : Fin n) : (first b y i).Safe (wide (size b y)) :=
  ((read_y b y 0).add ((frac_safe b y i).mul (shift_safe b y i))).weaken
    (by unfold wide unitBits; omega)

def terms (i : Fin n) : List (Fin n) → List Cell
  | [] => []
  | j :: s => inc b y i j :: terms j s

def total (i : Fin n) (s : List (Fin n)) : Cell :=
  let a := terms b y i s
  Cell.dot a.get (fun _ => Cell.read 1)

@[simp] lemma total_val (i : Fin n) (s : List (Fin n)) :
    (total b y i s).val = cost b y i s := by
  have e : ((terms b y i s).map Cell.val).sum = cost b y i s := by
    induction s generalizing i with
    | nil => simp [terms,cost]
    | cons j s ih => simp [terms,cost,ih,inc]
  rw [total,Cell.dot_val,← e]
  simp only [dotProduct,Cell.read,mul_one,← List.sum_ofFn,← Function.comp_def,
    ← List.map_ofFn,List.ofFn_get]

lemma total_safe {s : List (Fin n)} (i : Fin n) (hs : s.length ≤ n+1) :
    (total b y i s).Safe (sumBits (size b y)) := by
  have ht : (terms b y i s).length = s.length ∧
      ∀ x ∈ terms b y i s, Cell.Safe x (unitBits (size b y)) := by
    clear hs
    induction s generalizing i with
    | nil => simp [terms]
    | cons j s ih =>
      simp only [terms,List.length_cons,List.forall_mem_cons]
      exact ⟨by rw [(ih j).1],inc_safe b y i j,(ih j).2⟩
  have hl := ht.1.le.trans (hs.trans (Nat.succ_le_succ (n_le b y)))
  apply (Cell.dot_safe (x:=(terms b y i s).get) (y:=fun _ => Cell.read 1) (t:=3)
    (fun j => ht.2 _ (List.get_mem _ j)) (fun _ => Cell.read_safe (by decide))).weaken
  unfold sumBits
  gcongr

def last (wrap : Bool) (i j : Fin n) (s : List (Fin n)) :=
  ((total b y i s).sub (frac b j)).add
    (if wrap then ((Cell.read 1).sub (frac b j)).mul (shift b y i) else Cell.read 0)

@[simp] lemma last_val (wrap : Bool) (i j : Fin n) (s : List (Fin n)) :
    (last b y wrap i j s).val = finish b y wrap i j s := by
  cases wrap <;> simp [last,finish,Cell.read]

lemma last_safe {s : List (Fin n)} (wrap : Bool) (i j : Fin n) (hs : s.length ≤ n+1) :
    (last b y wrap i j s).Safe (wide (size b y)) := by
  have h := (total_safe b y i hs).sub (frac_safe b y j)
  unfold last
  split
  · exact (h.add (((Cell.read_safe (show rational 1 ≤ 3 by decide)).sub
      (frac_safe b y j)).mul (shift_safe b y i))).weaken (by unfold wide unitBits; omega)
  · exact (h.add (Cell.read_safe (show rational 0 ≤ 2 by decide))).weaken
      (by unfold wide unitBits; omega)

def below (x y : Cell) : Bool × ℕ :=
  let t := QueryBits.lt x.val y.val
  (t.1,x.work + y.work + t.2)

@[simp] lemma below_iff (x y : Cell) : (below x y).1 = true ↔ x.val < y.val :=
  QueryBits.lt_iff _ _

def compareBill (L : ℕ) := Cell.cap (wide L) + Cell.cap (wide L) + QueryBits.bound (wide L + wide L)

lemma below_work {x y : Cell} {L : ℕ} (hx : x.Safe (wide L)) (hy : y.Safe (wide L)) :
    (below x y).2 ≤ compareBill L :=
  Nat.add_le_add (Nat.add_le_add hx.2 hy.2) ((QueryBits.lt_cost_le _ _).trans
    (QueryBits.bound_mono (Nat.add_le_add hx.1 hy.1)))

end Mix722.Machine
