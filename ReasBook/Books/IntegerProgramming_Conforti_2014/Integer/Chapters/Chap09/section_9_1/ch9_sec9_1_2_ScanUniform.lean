/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordTableLimit

/-! Uniform cost of a complete Gram–Schmidt column. Bound the size of
the partial numerators and denominators by expressions for the sum so far,
without composing a polynomial once for each vector in the prefix. -/
namespace FlatnessBits.ScanUniform
open Conforti96.RationalOrthogonal EncodingSize Polynomial WordOrthogonalTable
open WordTableLimit (size entry)
open FractionExpr
variable {n : ℕ}

theorem component (x : Vec n) (i : Fin n) : EncodingSize.rational (x i) ≤ rationalVector x :=
  Finset.single_le_sum (f := fun j ↦ EncodingSize.rational (x j)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

theorem sum_le (f : Fin n → ℕ) {a b : ℕ} (hn : n ≤ a) (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ a*b := by
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i).trans
    (by simpa using Nat.mul_le_mul_right b hn)

def small (r : Vec n) (a : ℕ) : Prop :=
  ∀ j, ∃ e : Expr, val e = r j ∧ weight e ≤ a

theorem initial (r : Vec n) : small r (rationalVector r + 2) :=
  fun j ↦ ⟨.lit (r j), rfl, Nat.add_le_add_right (component r j) 2⟩

theorem small.next {r : Vec n} {a : ℕ} (hr : small r a) (q : ℚ) (v : Vec n) :
    small (r - q • v) (a + (EncodingSize.rational q + rationalVector v + 8)) := by
  intro j
  obtain ⟨e, he, hw⟩ := hr j
  refine ⟨.sub e (.mul (.lit q) (.lit (v j))), ?_, ?_⟩
  · simp [val, he]
  · have h := component v j
    simp only [weight]
    omega

theorem small.length {r : Vec n} {a : ℕ} (hr : small r a) :
    rationalVector r ≤ n * (2*a) := by
  rw [rationalVector_eq_sum]
  apply sum_le _ le_rfl
  intro j
  obtain ⟨e, he, hw⟩ := hr j
  rw [← he]
  exact (VertexLength.reduced_size e).trans (Nat.mul_le_mul_left _ hw)

theorem scan (x : Vec n) (T : Table n) (s b w : ℕ)
    (hx : rationalVector x + size T ≤ s)
    (hp : ∀ i, WordOrthogonalRatio.cost x (T i) + EncodingSize.rational (ratio x (T i)) ≤ b)
    (hq : ∀ r i, rationalVector r ≤ n * (2*w) →
      WordOrthogonalStep.cost r (T i) (ratio x (T i)) ≤
        WordOrthogonalStep.envelope.eval (n * (2*w) + s + b))
    (is : List (Fin n)) (r : Vec n) (a : ℕ) (hd : is.Nodup) (hr : small r a)
    (hw : a + is.length * (b + s + 8) ≤ w) :
    scanCost x T is r ≤ is.length * (b + WordOrthogonalStep.envelope.eval (n * (2*w) + s + b)) ∧
      small (r - ∑ i ∈ is.toFinset, ratio x (T i) • T i) w := by
  induction is generalizing r a with
  | nil =>
    simp only [scanCost, List.length_nil, Nat.zero_mul, Nat.add_zero, List.toFinset_nil,
      Finset.sum_empty, sub_zero] at hw ⊢
    refine ⟨le_rfl, fun j ↦ ?_⟩
    obtain ⟨e,he,hh⟩ := hr j
    exact ⟨e,he,hh.trans hw⟩
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hd
    have hn : i ∉ is.toFinset := by simpa using hi
    rw [List.length_cons, Nat.succ_mul] at hw
    have h := hp i
    have ht := entry T i
    have hc := hq r i (hr.length.trans (Nat.mul_le_mul_left _ (by omega)))
    obtain ⟨hc',hr'⟩ := ih _ _ hs (hr.next (ratio x (T i)) (T i)) (by omega)
    rw [scanCost, List.length_cons, Nat.succ_mul, List.toFinset_cons,
      Finset.sum_insert hn, sub_add_eq_sub_sub]
    exact ⟨by omega, hr'⟩

theorem uniform : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x : Vec n) (T : Table n) (j : Fin n),
    columnCost x T j + rationalVector (residual x T j) ≤ p.eval (rationalVector x + size T) := by
  obtain ⟨q, hq⟩ := WordVectorLimit.projection
  let w : Polynomial ℕ := X + 2 + X * (q + X + 8)
  let v := X * (2*w)
  refine ⟨X * (q + WordOrthogonalStep.envelope.comp (v + X + q)) + v, ?_⟩
  intro n x T j
  let s := rationalVector x + size T
  have hn : n ≤ s := (vector_size_ge x).trans (Nat.le_add_right _ _)
  have hl : ((Finset.Iio j).sort (· ≤ ·)).length ≤ s := by
    rw [Finset.length_sort]
    exact (Finset.card_le_univ _).trans (by simpa using hn)
  have hp (i : Fin n) : WordOrthogonalRatio.cost x (T i) + EncodingSize.rational (ratio x (T i)) ≤
      q.eval s := (hq x _).trans (evalMono _ (Nat.add_le_add_left (entry T i) _))
  have hm := scan x T s (q.eval s) (w.eval s) le_rfl hp (by
    intro r i hr
    have h := hp i
    have ht := entry T i
    exact (Nat.le_add_right _ _).trans ((WordOrthogonalStep.bound r (T i) _).trans
      (evalMono _ (by unfold WordOrthogonalStep.size; unfold s at *; omega)))) _ x _ (Finset.sort_nodup _ _) (initial x) (by
        simp only [w, eval_add, eval_mul, eval_X, eval_ofNat]
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.le_add_right _ _) _)
          (Nat.mul_le_mul_right _ hl))
  rw [Finset.sort_toFinset] at hm
  have hv : n * (2 * w.eval s) ≤ v.eval s := by
    simp only [v, eval_mul, eval_X, eval_ofNat]
    exact Nat.mul_le_mul_right _ hn
  rw [eval_add, eval_mul, eval_X, eval_add, eval_comp, eval_add, eval_add, eval_X]
  exact Nat.add_le_add (hm.1.trans (Nat.mul_le_mul hl (Nat.add_le_add_left
    (evalMono _ (Nat.add_le_add_right (Nat.add_le_add_right hv _) _)) _))) (hm.2.length.trans hv)

end FlatnessBits.ScanUniform
