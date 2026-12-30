/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ShortOptimizer

/-! Claim 1. Maintain annihilators of the already selected differences.
Their trailing coordinates form an identity matrix, so no pivot search is needed. -/
namespace EllipsoidCut.Grid.Frame
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}


def diff (y x : Vec n) (j : Fin n) := (Cell.read (y j)).sub (Cell.read (x j))
def prod (u y x : Vec n) := Cell.dot (fun j => Cell.read (u j)) (diff y x)
@[simp] lemma prod_val (u y x : Vec n) : (prod u y x).val = u ⬝ᵥ (y-x) := by
  simp [prod,diff,Cell.read,Pi.sub_def]

def select (H : ℕ) (p : Plan n) (x a : Vec n) :=
  let y := ask H p a
  let z := ask H p (-a)
  let t := prod a y.1 x
  let v := if t.val = 0 then z.1 else y.1
  (v,y.2+z.2+rationalVector a+put t+rationalVector v+1)

lemma cast_sub (u v : Vec n) : realVec (u-v) = realVec u - realVec v := by
  ext i
  simp [realVec]

lemma cast_neg (u : Vec n) : realVec (-u) = -realVec u := by
  ext i
  simp [realVec]

lemma select_spec {P : Set (V n)} {H : ℕ} (h : Body P H) (s : LinearOptimizationSolver P)
    (x a : Vec n) (ha : a ≠ 0) :
    let y := (select H s.program x a).1
    realVec y ∈ P ∧ rationalVector y ≤ H ∧ a ⬝ᵥ (y-x) ≠ 0 := by
  obtain ⟨hy,wy⟩ := ask_spec h s a
  obtain ⟨hz,wz⟩ := ask_spec h s (-a)
  simp only [select,prod_val]
  split
  · rename_i ey
    refine ⟨hz.1,wz,fun ez => ?_⟩
    have aux (v : Vec n) (e : a ⬝ᵥ (v-x) = 0) :
        realVec a ⬝ᵥ realVec v = realVec a ⬝ᵥ realVec x := by
      rw [dotProduct_sub,sub_eq_zero] at e
      rw [← cast_dot,← cast_dot,e]
    have ne : realVec a ≠ 0 := fun e => ha (inject (e.trans (by ext; simp [realVec])))
    apply affineSpan_ne_top_of_forall_dotProduct_eq (P:=P) (x0:=realVec x) ne _
      (h.convex.interior_nonempty_iff_affineSpan_eq_top.mp h.full)
    intro v hv
    have low := hz.2 v hv
    rw [cast_neg,neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at low
    exact le_antisymm ((hy.2 _ hv).trans_eq (aux _ ey)) ((aux _ ez).symm.trans_le low)
  · exact ⟨hy.1,wy,by assumption⟩

structure Table (n : ℕ) where
  row : Fin n → Vec n
  pt : Fin n → Vec n

structure Valid (P : Set (V n)) (H : ℕ) (x : Vec n) (k : ℕ) (t : Table n) : Prop where
  mem : ∀ i, realVec (t.pt i) ∈ P
  bits : ∀ i, rationalVector (t.pt i) ≤ H
  tail : ∀ i j : Fin n, k ≤ j.val → t.row i j = if j=i then 1 else 0
  orth : ∀ i j : Fin n, j.val < k → t.row i ⬝ᵥ (t.pt j-x) = 0
  trivial : ∀ u : V n, (∀ j : Fin n, k ≤ j.val → u j = 0) →
    (∀ j : Fin n, j.val < k → u ⬝ᵥ realVec (t.pt j-x) = 0) → u = 0

def start (x : Vec n) : Table n :=
  ⟨fun i j => if j=i then 1 else 0,fun _ => x⟩

lemma start_valid {P : Set (V n)} {H : ℕ} {x : Vec n} (hx : realVec x ∈ P)
    (hw : rationalVector x ≤ H) : Valid P H x 0 (start x) :=
  ⟨fun _ => hx,fun _ => hw,fun _ _ _ => rfl,fun _ _ h => by omega,
    fun _ h _ => funext fun j => h j (Nat.zero_le _)⟩

def entry (u a y x : Vec n) (j : Fin n) :=
  (Cell.read (u j)).sub (((prod u y x).div (prod a y x)).mul (Cell.read (a j)))

def pivot (t : Table n) (i : Fin n) (y x : Vec n) : Table n × ℕ :=
  let r := Vector.ofFn fun j => Vector.ofFn (entry (t.row j) (t.row i) y x)
  let z := Vector.ofFn fun j => if j=i then y else t.pt j
  (⟨fun j k => ((r.get j).get k).val,fun j => z.get j⟩,
    ∑ j, (n+1+rationalVector (z.get j)+∑ k, put ((r.get j).get k)))

lemma pivot_row (t : Table n) (i : Fin n) (y x : Vec n) (j : Fin n) :
    (pivot t i y x).1.row j =
      t.row j - (t.row j ⬝ᵥ (y-x) / (t.row i ⬝ᵥ (y-x))) • t.row i := by
  funext k
  simp [pivot,entry,Cell.read]

lemma pivot_valid {P : Set (V n)} {H : ℕ} {x y : Vec n} {t : Table n} {i : Fin n}
    (h : Valid P H x i.val t) (hy : realVec y ∈ P) (hw : rationalVector y ≤ H)
    (hne : t.row i ⬝ᵥ (y-x) ≠ 0) : Valid P H x (i.val+1) (pivot t i y x).1 := by
  have pt (j) : (pivot t i y x).1.pt j = if j=i then y else t.pt j := by simp [pivot]
  refine ⟨fun j => ?_,fun j => ?_,?_,?_,?_⟩
  · rw [pt]; split <;> [exact hy; exact h.mem _]
  · rw [pt]; split <;> [exact hw; exact h.bits _]
  · intro j k hk
    have ne : k ≠ i := by omega
    simp [pivot_row,h.tail j k (by omega),h.tail i k (by omega),ne]
  · intro j k hk
    rw [pt,pivot_row,sub_dotProduct,smul_dotProduct,smul_eq_mul]
    split
    · rw [div_mul_cancel₀ _ hne,sub_self]
    · rw [h.orth j k (by omega),h.orth i k (by omega),mul_zero,sub_zero]
  · intro u hu hv
    let a := realVec (t.row i)
    have eq : u - u i • a = 0 := by
      apply h.trivial
      · intro j hj
        by_cases he : j=i
        · subst j
          simp [a,realVec,h.tail i i le_rfl]
        · simp [a,realVec,h.tail i j hj,he,hu j (by omega)]
      · intro j hj
        have hj' := hv j (by omega)
        rw [pt,if_neg (show j ≠ i by omega)] at hj'
        rw [sub_dotProduct,hj',smul_dotProduct,show a = realVec (t.row i) from rfl,
          ← FixedQuery.cast_dot,h.orth i j hj,Rat.cast_zero,smul_zero,sub_zero]
    have e := hv i (by omega)
    rw [pt,if_pos rfl,sub_eq_zero.mp eq,smul_dotProduct,smul_eq_mul,
      show a = realVec (t.row i) from rfl,← FixedQuery.cast_dot] at e
    have z := (mul_eq_zero.mp e).resolve_right (by exact_mod_cast hne)
    rw [sub_eq_zero.mp eq,z,zero_smul]

end EllipsoidCut.Grid.Frame
