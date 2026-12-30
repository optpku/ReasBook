/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionMasks

/-! Row-major selection bits for all pairs followed by singleton rows. -/
namespace FlatnessBits.ProjectionPairs
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ)

def pos : Bits := (List.finRange m).map fun i ↦ decide (0 < A i (Fin.last n))
def neg : Bits := (List.finRange m).map fun i ↦ decide (A i (Fin.last n) < 0)
def zeros : Bits := (List.finRange m).map fun i ↦ decide (A i (Fin.last n) = 0)
def pairs := (pos A).flatMap (fun p ↦ (neg A).map fun q ↦ p && q)
def bits := pairs A ++ zeros A

def candidates (m : ℕ) : List (Projection.Index m) :=
  (List.finRange m ×ˢ List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr

def keep {α : Type} : Bits → List α → List α
  | b :: bs, x :: xs => if b then x :: keep bs xs else keep bs xs
  | _, _ => []

theorem keep_map {α β : Type} (p : α → Bool) (f : α → β) (xs : List α)
    (bs : Bits) (ys : List β) :
    keep (xs.map p ++ bs) (xs.map f ++ ys) = (xs.filter p).map f ++ keep bs ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [keep,h,ih]

theorem keep_pairs {α β γ : Type} (p : α → Bool) (q : β → Bool)
    (f : α × β → γ) (xs : List α) (ys : List β) (bs : Bits) (zs : List γ) :
    keep ((xs.map p).flatMap (fun a ↦ (ys.map q).map fun b ↦ a && b) ++ bs)
        ((xs ×ˢ ys).map f ++ zs) =
      (xs.filter p ×ˢ ys.filter q).map f ++ keep bs zs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.flatMap_cons, List.append_assoc, List.product_cons,
      List.map_append, List.append_assoc, List.map_map, List.map_map, keep_map, ih]
    cases h : p x <;> simp [Function.comp_def,h,List.product_cons]

theorem execution : keep (pairs A ++ zeros A) (candidates m) = Projection.rows A := by
  unfold candidates pairs pos neg zeros Projection.rows
  rw [keep_pairs]
  have h (p : Fin m → Bool) :
      keep ((List.finRange m).map p) ((List.finRange m).map (Sum.inr : Fin m → Projection.Index m)) =
      ((List.finRange m).filter p).map Sum.inr := by
    simpa [keep] using keep_map p (Sum.inr : Fin m → Projection.Index m) (List.finRange m) [] []
  rw [h]

theorem pairs_length : (pairs A).length = m * m := by
  have aux (bs : Bits) :
      (bs.flatMap fun p ↦ (neg A).map fun q ↦ p && q).length = bs.length * m := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
      simp [neg, Nat.add_comm]
  rw [pairs, aux, pos, List.length_map, List.length_finRange]

theorem bits_length : (bits A).length = m * m + m := by
  rw [bits, List.length_append, pairs_length, zeros, List.length_map, List.length_finRange]

theorem candidates_length (m : ℕ) : (candidates m).length = m * m + m := by
  simp [candidates,List.length_product]

end FlatnessBits.ProjectionPairs
