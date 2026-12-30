/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Charges

/-! A charged relaxation, including rejected continuations. The bill is
an observation of the computation. Billing counters are not input data. -/
namespace Mix722.Machine
open EncodingSize EllipsoidCut.Grid
variable {n : ℕ} (b : Fin n → ℚ) (y : Fin (n+1) → ℚ)

/-- Slots on the sequential bit tapes. A path stores its length and at most
n+1 indices. An arc stores a presence flag, two vertices and a rational.
We can also store one scratch term or one input coordinate in a slot. -/
def indexBits (L : ℕ) := L+4
def pathBits (L : ℕ) := (L+2)*indexBits L
def arcBits (L : ℕ) := 1+2*indexBits L+wide L
def slot (L : ℕ) := pathBits L + arcBits L
def scan (L : ℕ) := (L+2)*(L+2)*slot L

/-- One full padded tape pass per indexed transfer, allowing even a
sequential implementation of Vector.get. Per list term: six input reads
(two fractions and a shift), one path index, one term write and two term
reads. Two more passes cover the advancing counters and composed indices
of the dot-product scan. Two passes per list for its length and result. -/
def listIO (L : ℕ) := (2 + 12*(L+1))*scan L

/-- A shared transfer allowance for one comparison or one arc instruction:
two lists, eight reads for a pair of guards, six reads for the final
correction, plus table access, copies, Fin tests, loop and tag transfers. -/
def traffic (L : ℕ) := 2*listIO L + (8+6+12)*scan L

lemma vertex_width {L : ℕ} (h : n ≤ L) (i : Fin (n+2)) : i.val.size ≤ indexBits L := by
  apply Nat.size_le.mpr
  exact lt_of_lt_of_le (show i.val < indexBits L by unfold indexBits; omega)
    (Nat.lt_two_pow_self.le)

lemma path_width {L : ℕ} (h : n ≤ L) (s : List (Fin n)) (hs : s.length ≤ n+1) :
    (s.length+1)*indexBits L ≤ pathBits L :=
  Nat.mul_le_mul_right _ (by omega)

abbrev Table (n : ℕ) := Vector (Vector (List (Fin n)) n) n
def atPair (T : Table n) (i j : Fin n) := (T.get i).get j

def stepTest (i j : Fin n) : Bool × ℕ :=
  let d := below (frac b i) (frac b j)
  (decide (i < j) && d.1,d.2)

def endTest (i j : Fin n) : Bool × ℕ :=
  let d := stepTest b i j
  (decide (i = j) || d.1,d.2)

@[simp] lemma step_ok (i j : Fin n) : (stepTest b i j).1 = true ↔ Step b i j := by
  simp [stepTest,Step]
@[simp] lemma end_ok (i j : Fin n) : (endTest b i j).1 = true ↔ Endpoints b i j := by
  simp [endTest,Endpoints]

lemma frac_wide (i : Fin n) : (frac b i).Safe (wide (size b y)) :=
  (frac_safe b y i).weaken (by unfold wide unitBits; omega)
lemma step_work (i j : Fin n) : (stepTest b i j).2 ≤ compareBill (size b y) :=
  below_work (frac_wide b y i) (frac_wide b y j)
lemma end_work (i j : Fin n) : (endTest b i j).2 ≤ compareBill (size b y) :=
  step_work b y i j

def choices (T : Table n) (i j : Fin n) (l : List (Fin n)) :=
  ((l.filter fun k => decide (Step b i k ∧ Endpoints b k j)).map
    fun k => k :: atPair T k j)

/-- The recursive winner is bound once. A tie selects the earlier
continuation, exactly as in Routes.best. -/
def choose (L : ℕ) (T : Table n) (i j : Fin n) :
    List (Fin n) → List (Fin n) × ℕ
  | [] => (direct i j,scan L)
  | k :: l =>
    let r := choose L T i j l
    let g := stepTest b i k
    let h := endTest b k j
    let w := r.2 + traffic L + g.2 + h.2
    if g.1 && h.1 then
      let s := k :: atPair T k j
      let d := below (total b y i r.1) (total b y i s)
      (if d.1 then r.1 else s,w+d.2)
    else (r.1,w)

lemma choose_eq (L : ℕ) (T : Table n) (i j : Fin n) (l : List (Fin n)) :
    (choose b y L T i j l).1 = best (cost b y i) (direct i j) (choices b T i j l) := by
  induction l with
  | nil => simp [choose,choices,best]
  | cons k l ih =>
    by_cases h : Step b i k ∧ Endpoints b k j
    · have e := (step_ok b i k).mpr h.1
      have f := (end_ok b k j).mpr h.2
      simp only [choose,e,f,Bool.and_self,if_true,ih,choices,List.filter_cons,decide_eq_true h,
        List.map_cons,best]
      split
      next ha =>
        rw [if_neg (not_le.mpr (by simpa using ha))]
      next ha =>
        rw [if_pos (le_of_not_gt (by simpa using ha))]
    · have e : ((stepTest b i k).1 && (endTest b k j).1) = false := by
        apply Bool.eq_false_iff.mpr
        intro hf
        rw [Bool.and_eq_true,step_ok,end_ok] at hf
        exact h hf
      simp only [choose,e,Bool.false_eq_true,if_false,ih,choices,List.filter_cons,
        decide_eq_false h]

def trial (L : ℕ) := traffic L + compareBill L + compareBill L + compareBill L

lemma choose_bound (T : Table n) (i j : Fin n) (l : List (Fin n)) (d : ℕ)
    (hd : d ≤ n) (ht : ∀ a c, (atPair T a c).length ≤ d) :
    let L := size b y
    let r := choose b y L T i j l
    r.1.length ≤ d+1 ∧ r.2 ≤ scan L + l.length*trial L := by
  induction l with
  | nil =>
    simp only [choose,List.length_nil,zero_mul,add_zero,le_refl,and_true]
    unfold direct
    split <;> simp
  | cons k l ih =>
    dsimp only at ih ⊢
    rw [choose,List.length_cons,Nat.succ_mul]
    dsimp only
    have hg := step_work b y i k
    have hh := end_work b y k j
    have hk : (k :: atPair T k j).length ≤ d+1 := Nat.succ_le_succ (ht k j)
    obtain ⟨hr,hw⟩ := ih
    split
    · have ha := (total_safe b y i (hr.trans (Nat.succ_le_succ hd))).weaken
        (show sumBits (size b y) ≤ wide (size b y) by unfold wide; omega)
      have hb := (total_safe b y i (hk.trans (Nat.succ_le_succ hd))).weaken
        (show sumBits (size b y) ≤ wide (size b y) by unfold wide; omega)
      have hc := below_work ha hb
      dsimp only
      constructor
      · split <;> assumption
      · unfold trial at *
        omega
    · dsimp only
      exact ⟨hr,by unfold trial at *; omega⟩

end Mix722.Machine
