/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldOffset

namespace FlatnessBits.SystemOffsets
open FieldOffset SystemFrames
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def fields := entries ⟨m,n,A,b⟩
def body := (fields A b).flatMap rational

theorem layout : system A b = natural m ++ natural n ++ body A b :=
  encode ⟨m,n,A,b⟩

theorem width (i : Fin m) : m ≤ (body A b).length ∧ n ≤ (body A b).length := by
  have ht : (fields A b).length = m * n + m := count ⟨m,n,A,b⟩
  have hl (xs : List ℚ) : xs.length ≤ (xs.flatMap rational).length := by
    induction xs with
    | nil => exact le_rfl
    | cons q xs ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append,rational_length]
      omega
  have hh := hl (fields A b)
  have hn := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
  rw [Nat.one_mul] at hn
  unfold body
  omega

theorem split {α : Type} {d : ℕ} (v : Fin d → α) (j : Fin d) :
    ∃ l r, List.ofFn v = l ++ v j :: r ∧ l.length = j.val := by
  have hj : j.val < (List.ofFn v).length := by simpa using j.isLt
  refine ⟨(List.ofFn v).take j.val,(List.ofFn v).drop (j.val + 1),?_,?_⟩
  · have e := List.take_append_drop j.val (List.ofFn v)
    rw [List.drop_eq_getElem_cons hj,List.getElem_ofFn] at e
    exact e.symm
  · rw [List.length_take,min_eq_left hj.le]

theorem flat_rows (xs : List (Fin n → ℚ)) :
    (xs.flatMap List.ofFn).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem matrix_split (i : Fin m) (j : Fin n) :
    ∃ l r, fields A b = l ++ A i j :: r ∧ l.length = i.val * n + j.val := by
  obtain ⟨u,v,h,hl⟩ := split (fun k => A k) i
  obtain ⟨xs,ys,hx,hy⟩ := split (A i) j
  refine ⟨u.flatMap List.ofFn ++ xs,ys ++ (v.flatMap List.ofFn ++ List.ofFn b),?_,?_⟩
  · change (List.ofFn (fun k => A k)).flatMap List.ofFn ++ List.ofFn b = _
    rw [h,List.flatMap_append,List.flatMap_cons,hx]
    simp only [List.append_assoc,List.cons_append]
  · rw [List.length_append,flat_rows,hl,hy]

theorem rhs_split (i : Fin m) :
    ∃ l r, fields A b = l ++ b i :: r ∧ l.length = m * n + i.val := by
  obtain ⟨xs,ys,hx,hy⟩ := split b i
  refine ⟨(List.ofFn (fun k => A k)).flatMap List.ofFn ++ xs,ys,?_,?_⟩
  · change (List.ofFn (fun k => A k)).flatMap List.ofFn ++ List.ofFn b = _
    rw [hx,List.append_assoc]
  · rw [List.length_append,flat_rows,List.length_ofFn,hy]

theorem access (row : Fin m) (i j : ℕ) (hi : i ≤ m) (q : ℚ)
    (hs : ∃ l r, fields A b = l ++ q :: r ∧ l.length = i * n + j) :
    offset.Emits (address j i n (body A b)) (rational q) := by
  obtain ⟨l,r,he,hl⟩ := hs
  have hw := width A b row
  simp only [body,he,List.flatMap_append,List.flatMap_cons] at hw ⊢
  exact FieldOffset.read _ _ _ _ _ _ hl (hi.trans hw.1) hw.2

theorem matrix (i : Fin m) (j : Fin n) :
    cell.Emits (query j.val i.val (system A b)) (rational (A i j)) := by
  rw [layout]
  exact cell_ok (access A b i i.val j.val i.isLt.le _ (matrix_split A b i j))

theorem rhs (i : Fin m) :
    offset.Emits (natural i.val ++ system A b) (rational (b i)) := by
  rw [layout,List.append_assoc]
  exact access A b i m i.val le_rfl _ (rhs_split A b i)

end FlatnessBits.SystemOffsets
