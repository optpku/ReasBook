/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexList
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexLength
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMean

/-! Fixed-dimensional encoding budget for a list of feasible intersections,
counting all repeated tuples and the entries read by the centroid routine. -/
namespace FlatnessBits.VertexBudget
open Polynomial EncodingSize
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def size := n + rational_linear_system_encoding_size A b
def volume (xs : List (Fin n → ℚ)) := (xs.map rationalVector).sum

theorem entry (xs : List (Fin n → ℚ)) (x : Fin n → ℚ) (h : x ∈ xs) :
    rationalVector x ≤ volume xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [volume,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hx
    · exact Nat.le_add_right _ _
    · exact (ih hx).trans (Nat.le_add_left _ _)

theorem cap : (VertexList.points A b).length ≤ (size A b)^n := by
  rw [VertexList.points,List.length_map]
  apply (List.length_filter_le _ _).trans
  rw [VertexTest.tuples_length]
  have := vector_size_ge b
  exact Nat.pow_le_pow_left (by unfold size rational_linear_system_encoding_size; omega) _

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    let xs := VertexList.points U v
    d + xs.length + volume xs ≤ p.eval (size U v) := by
  obtain ⟨q,hq⟩ := VertexLength.polynomial
  refine ⟨X + X^d + X^d*q,?_⟩
  intro r U v
  have aux (ys : List (Fin d → ℚ)) (h : ∀ y ∈ ys, y ∈ VertexList.points U v) :
      volume ys ≤ ys.length * q.eval (size U v) := by
    induction ys with
    | nil => simp [volume]
    | cons y ys ih =>
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (h y List.mem_cons_self)
      have hu := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp ht).2).1
      have he := hq U v t (isUnit_iff_ne_zero.mpr hu)
      rw [volume,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
        Nat.add_comm (_ * _)]
      exact Nat.add_le_add he (ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
  have hl := cap U v
  simp only [eval_add,eval_X,eval_pow,eval_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_add_right _ _) hl)
    ((aux _ (fun _ h ↦ h)).trans (Nat.mul_le_mul_right _ hl))

theorem mean_bound (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    let xs := VertexList.points U v
    volume xs + WordMean.cost xs + rationalVector (WordMean.mean xs) ≤ p.eval (size U v) := by
  obtain ⟨p,hp⟩ := polynomial d
  obtain ⟨q,hq⟩ := WordMean.polynomial
  refine ⟨p + q.comp p,?_⟩
  intro r U v
  simp only [eval_add,eval_comp,Nat.add_assoc]
  exact Nat.add_le_add ((Nat.le_add_left _ _).trans (hp U v))
    ((hq _).trans (evalMono _ (hp U v)))

end FlatnessBits.VertexBudget
