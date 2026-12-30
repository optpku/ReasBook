/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Pivots

/-! Control the sizes of the normalized rows by uniqueness of a square system.
The system is only a proof device. The program performs the row updates directly. -/
namespace EllipsoidCut.Grid.Frame
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}

def delta (H : ℕ) := 4*(H+H+2)+15

lemma diff_safe {H : ℕ} {x y : Vec n} (hx : rationalVector x ≤ H)
    (hy : rationalVector y ≤ H) (j : Fin n) : Cell.Safe (diff y x j) (delta H) :=
  (Cell.read_safe ((coord_bits _ j).trans hy)).sub (Cell.read_safe ((coord_bits _ j).trans hx))

def system (t : Table n) (x : Vec n) (k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun j => if j.val < k then t.pt j-x else Pi.single j 1

def systemBits (n H : ℕ) := n*(n*(delta H+3))+n*3

lemma unit_bits (i j : Fin n) : rational (if j=i then 1 else 0) ≤ 3 := by
  split <;> decide

theorem row_bound :
    ∃ σ : Polynomial ℕ, ∀ {n H k : ℕ} {P : Set (V n)} {x : Vec n} {t : Table n},
      Valid P H x k t → rationalVector x ≤ H →
      ∀ i, rationalVector (t.row i) ≤ σ.eval (systemBits n H) := by
  obtain ⟨σ,hσ⟩ := square_rational_linear_system_has_small_rational_solution
  refine ⟨σ,?_⟩
  intro n H k P x t h hx i
  let A := system t x k
  let b := fun j : Fin n => if j.val < k then (0:ℚ) else if j=i then 1 else 0
  have row (j : Fin n) : A j = if j.val < k then t.pt j-x else Pi.single j 1 := rfl
  have eq : A.mulVec (t.row i) = b := by
    funext j
    change A j ⬝ᵥ t.row i = b j
    simp only [row,b]
    split
    · rw [dotProduct_comm,h.orth i j (by assumption)]
    · rw [single_dotProduct,one_mul,h.tail i j (by omega)]
  have sm : rational_linear_system_encoding_size A b ≤ systemBits n H := by
    refine Nat.add_le_add ?_ (vec_le fun j => ?_)
    · have ha (j) : rationalVector (A j) ≤ n*(delta H+3) := by
        apply vec_le
        intro l
        simp only [row]
        split
        · have d := (diff_safe hx (h.bits j) l).1
          simpa [diff,Cell.read] using (d.trans (Nat.le_add_right _ 3))
        · simp only [Pi.single_apply]
          exact (unit_bits j l).trans (Nat.le_add_left _ _)
      simpa [rational_matrix_encoding_size] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ha j)
    · unfold b
      split <;> [decide; exact unit_bits _ _]
  obtain ⟨v,hv,hw⟩ := hσ n A b ⟨realVec (t.row i),by
    funext j
    change realVec (A j) ⬝ᵥ realVec (t.row i) = _
    rw [← cast_dot,show A j ⬝ᵥ t.row i = b j from congrFun eq j]⟩
  have diff0 (j) : A j ⬝ᵥ (t.row i-v) = 0 := by
    rw [dotProduct_sub,show A j ⬝ᵥ t.row i = b j from congrFun eq j,
      show A j ⬝ᵥ v = b j from congrFun hv j,sub_self]
  have hu : realVec (t.row i-v) = 0 := by
    apply h.trivial
    · intro j hj
      have e := diff0 j
      simp only [row,if_neg (not_lt.mpr hj),single_dotProduct,one_mul] at e
      simp only [realVec,e,Rat.cast_zero]
    · intro j hj
      have e := diff0 j
      simp only [row,if_pos hj] at e
      rw [dotProduct_comm,← cast_dot,e,Rat.cast_zero]
  rw [sub_eq_zero.mp (inject (hu.trans (show (0:V n) = realVec 0 by ext; simp [realVec])))]
  exact hw.trans (poly_mono σ sm)

def prodBits (n H C : ℕ) := 2*(n*C+n*delta H)+3
def entryBits (n H C : ℕ) :=
  let w := prodBits n H C
  4*(C+(2*((2*(w+w+2)+3)+C)+3)+2)+15
def pivotCost (n H C : ℕ) :=
  let w := entryBits n H C
  n*(n+1+H+n*(Cell.cap w+w))

lemma prod_safe {C H : ℕ} {a x y : Vec n} (ha : rationalVector a ≤ C)
    (hx : rationalVector x ≤ H) (hy : rationalVector y ≤ H) :
    Cell.Safe (prod a y x) (prodBits n H C) :=
  Cell.dot_safe (fun j => Cell.read_safe ((coord_bits a j).trans ha)) (diff_safe hx hy)

lemma put_le {s : ℕ} {a : Cell} (h : Cell.Safe a s) : put a ≤ Cell.cap s+s :=
  Nat.add_le_add h.2 h.1

lemma sum_le {f : Fin n → ℕ} {m : ℕ} (h : ∀ i, f i ≤ m) : ∑ i, f i ≤ n*m := by
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

lemma pivot_le {P : Set (V n)} {H C : ℕ} {x y : Vec n} {t : Table n} {i : Fin n}
    (h : Valid P H x i.val t) (hx : rationalVector x ≤ H) (hy : rationalVector y ≤ H)
    (hr : ∀ j, rationalVector (t.row j) ≤ C) :
    (pivot t i y x).2 ≤ pivotCost n H C := by
  simp only [pivot,pivotCost,Vector.get_ofFn]
  apply sum_le
  intro j
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _) (sum_le fun l => put_le ?_)
  · split <;> [exact hy; exact h.bits j]
  · exact (Cell.read_safe ((coord_bits _ l).trans (hr j))).sub
      (((prod_safe (hr j) hx hy).div (prod_safe (hr i) hx hy)).mul
        (Cell.read_safe ((coord_bits _ l).trans (hr i))))

end EllipsoidCut.Grid.Frame
