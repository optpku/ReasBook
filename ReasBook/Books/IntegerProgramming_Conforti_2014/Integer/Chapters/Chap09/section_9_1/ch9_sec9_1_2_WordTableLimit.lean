/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordVectorLimit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordOrthogonalTable

/-! For fixed table dimension, bound the word arithmetic subtotal and
the encoded output together. The inductive bounds allow a fresh
polynomial for each length of the scan and of the table prefix. -/
namespace FlatnessBits.WordTableLimit
open Conforti96.RationalOrthogonal EncodingSize Polynomial WordOrthogonalTable
variable {n : ℕ}

def size (T : Table n) := ∑ i, rationalVector (T i)

theorem entry (T : Table n) (i : Fin n) : rationalVector (T i) ≤ size T :=
  Finset.single_le_sum (f := fun j ↦ rationalVector (T j))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem scan_bound (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x : Vec n) (T : Table n)
    (is : List (Fin n)) (r : Vec n), is.Nodup → is.length ≤ k →
    scanCost x T is r + rationalVector (r - ∑ i ∈ is.toFinset, ratio x (T i) • T i) ≤
      p.eval (rationalVector x + size T + rationalVector r) := by
  induction k with
  | zero =>
    refine ⟨X,?_⟩
    intro n x T is r _ h
    have he : is = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [he,scanCost] using Nat.le_add_left (rationalVector r) (rationalVector x + size T)
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨p,hp⟩ := WordVectorLimit.projection
    obtain ⟨q,hq⟩ := WordVectorLimit.step
    let w := q.comp (X+p)
    refine ⟨X + p + w + u.comp (X+w),?_⟩
    intro n x T is r hd hl
    let s := rationalVector x + size T + rationalVector r
    simp only [eval_add,eval_comp,eval_X]
    cases is with
    | nil =>
      simp only [scanCost,List.toFinset_nil,Finset.sum_empty,sub_zero]
      omega
    | cons i is =>
      obtain ⟨hi,hs⟩ := List.nodup_cons.mp hd
      have hn : i ∉ is.toFinset := by simpa using hi
      have ht := entry T i
      have hc := (hp x (T i)).trans (evalMono p (show _ ≤ s by unfold s; omega))
      have hv : WordOrthogonalStep.cost r (T i) (ratio x (T i)) +
          rationalVector (r - ratio x (T i) • T i) ≤ w.eval s := by
        rw [show w.eval s = q.eval (s+p.eval s) by simp [w]]
        exact (hq r (T i) _).trans (evalMono q (by unfold s at *; omega))
      have hr := hu x T is (r - ratio x (T i) • T i) hs (by simpa using hl)
      have hb := hr.trans (evalMono u (show _ ≤ s + w.eval s by unfold s at *; omega))
      simp only [scanCost,List.toFinset_cons,Finset.sum_insert hn,sub_add_eq_sub_sub]
      unfold s at *
      omega

theorem column_bound (n : ℕ) : ∃ p : Polynomial ℕ,
    ∀ (x : Vec n) (T : Table n) (j : Fin n),
      columnCost x T j + rationalVector (residual x T j) ≤
        p.eval (rationalVector x + size T) := by
  obtain ⟨p,hp⟩ := scan_bound n
  refine ⟨p.comp (2*X),?_⟩
  intro x T j
  have h := hp x T ((Finset.Iio j).sort (· ≤ ·)) x (Finset.sort_nodup _ _) (by
    rw [Finset.length_sort]
    exact (Finset.card_le_univ _).trans (by simp))
  rw [Finset.sort_toFinset] at h
  rw [eval_comp,eval_mul,eval_ofNat,eval_X]
  exact h.trans (evalMono p (by omega))

theorem size_update (T : Table n) (j : Fin n) (v : Vec n) :
    size (Function.update T j v) ≤ size T + rationalVector v := by
  calc
    _ ≤ ∑ i, (rationalVector (T i) + if i = j then rationalVector v else 0) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases h : i = j
      · subst i
        simpa using Nat.le_add_left (rationalVector v) (rationalVector (T j))
      · simp [h]
    _ = _ := by simp [Finset.sum_add_distrib,size]

theorem prefix_bound (n m : ℕ) : ∃ p : Polynomial ℕ, ∀ A : Table n,
    cost A m + size (table A m) ≤ p.eval (size A) := by
  induction m with
  | zero =>
    refine ⟨C (size (0 : Table n)),fun A ↦ ?_⟩
    simp [cost,table]
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := column_bound n
    refine ⟨p + q.comp (X+p),?_⟩
    intro A
    have ht := hp A
    simp only [cost,table,eval_add,eval_comp,eval_X]
    by_cases hm : m < n
    · rw [dif_pos hm,dif_pos hm]
      let j : Fin n := ⟨m,hm⟩
      have hx := entry A j
      have hc := (hq (A j) (table A m) j).trans (evalMono q
        (show _ ≤ size A + p.eval (size A) by omega))
      have hu := size_update (table A m) j (residual (A j) (table A m) j)
      unfold j at hc hu
      omega
    · rw [dif_neg hm,dif_neg hm]
      omega

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ A : Table n,
    WordOrthogonalTable.cost A n + (∑ j, EncodingSize.rationalVector (table A n j)) ≤
      p.eval (∑ j, EncodingSize.rationalVector (A j)) :=
  prefix_bound n n

end FlatnessBits.WordTableLimit
