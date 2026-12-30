/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RestoreSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Adder
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Shift
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Product
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Signed

/-! Arithmetic execution for (9.9). The bits returned by the subprograms
feed the next operation. Only the instructions executed by the two-stack
programs enter this counter. Host traversal, word conversion and framing
are outside it. -/
open scoped Matrix

namespace FlatnessBits.Binary

variable {n k : ℕ}

def multiply := product add double
def mulCost (w : ℕ) := w * (addCost w + doubleCost w)
def termCost (w : ℕ) := mulCost w + addCost w

theorem multiply_word (w : ℕ) (x y : ℤ) :
    multiply (word w x) (word w y) = some (word w (x * y), mulCost w) :=
  product_word (add_word w) (double_word w) x y

/-- Compute a translated dot product. No host integer addition or
multiplication of the coordinate values occurs in this loop. -/
def accumulate (d y : Fin k → Bits) (base : Bits) : List (Fin k) → Option (Bits × ℕ)
  | [] => some (base, 0)
  | j :: js => do
    let (s, c) ← accumulate d y base js
    let (p, t) ← multiply (d j) (y j)
    let (z, u) ← add s p
    return (z, c + t + u)

theorem accumulate_word (w : ℕ) (d y : Fin k → ℤ) (base : ℤ) (js : List (Fin k)) :
    accumulate (word w ∘ d) (word w ∘ y) (word w base) js =
      some (word w (base + (js.map fun j ↦ d j * y j).sum), js.length * termCost w) := by
  induction js with
  | nil => simp [accumulate]
  | cons j js ih =>
    rw [accumulate, ih, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    simp only [Function.comp_apply, Option.bind_eq_bind, Option.bind, Option.pure_def,
      multiply_word, add_word]
    rw [show base + (d j * y j + (js.map fun i ↦ d i * y i).sum) =
      base + (js.map fun i ↦ d i * y i).sum + d j * y j by ring, Nat.add_assoc]
    rfl

def collect (f : Fin n → Option (Bits × ℕ)) : List (Fin n) → Option (List Bits × ℕ)
  | [] => some ([], 0)
  | i :: is => do
    let (v, t) ← f i
    let (vs, c) ← collect f is
    return (v :: vs, t + c)

theorem collect_spec (f : Fin n → Option (Bits × ℕ)) (g : Fin n → Bits) (cost : ℕ)
    (h : ∀ i, f i = some (g i, cost)) (is : List (Fin n)) :
    collect f is = some (is.map g, is.length * cost) := by
  induction is with
  | nil => simp [collect]
  | cons i is ih => simp [collect, h, ih, Nat.succ_mul, Nat.add_comm]

def affine (D : Fin n → Fin k → Bits) (x : Fin n → Bits) (y : Fin k → Bits) :=
  collect (fun i ↦ accumulate (D i) y (x i) (List.finRange k)) (List.finRange n)

def affineCost (n k w : ℕ) := n * (k * termCost w)

theorem affine_word (w : ℕ) (D : Matrix (Fin n) (Fin k) ℤ) (x : Fin n → ℤ) (y : Fin k → ℤ) :
    affine (fun i ↦ word w ∘ D i) (word w ∘ x) (word w ∘ y) =
      some (List.ofFn (word w ∘ restore D x y), affineCost n k w) := by
  have h (i : Fin n) :
      accumulate (word w ∘ D i) (word w ∘ y) ((word w ∘ x) i) (List.finRange k) =
        some ((word w ∘ restore D x y) i, k * termCost w) := by
    simp only [Function.comp_apply, accumulate_word, List.length_finRange, ← List.ofFn_eq_map,
      List.sum_ofFn, restore, Pi.add_apply, Matrix.mulVec, dotProduct]
  simpa only [List.length_finRange, ← List.ofFn_eq_map, affine, affineCost] using
    collect_spec _ (word w ∘ restore D x y) (k * termCost w) h (List.finRange n)

def unpack (n : ℕ) (xs : List Bits) : Option (Fin n → ℤ) :=
  if h : xs.length = n then some (fun i ↦ decode (xs.get (Fin.cast h.symm i))) else none

theorem unpack_word (w : ℕ) (x : Fin n → ℤ) (hx : ∀ i, EncodingSize.integer (x i) ≤ w) :
    unpack n (List.ofFn (word w ∘ x)) = some x := by
  unfold unpack
  rw [dif_pos List.length_ofFn]
  congr 1
  funext i
  rw [List.get_ofFn]
  exact decode_word w _ (hx i)

def recover (D : Matrix (Fin n) (Fin k) ℤ) (x : Fin n → ℤ) (y : Fin k → ℤ) :
    Option ((Fin n → ℤ) × ℕ) := do
  let w := RestoreSize.inputSize D x y
  let (xs, t) ← affine (fun i ↦ word w ∘ D i) (word w ∘ x) (word w ∘ y)
  let z ← unpack n xs
  return (z, t)

theorem recover_spec (D : Matrix (Fin n) (Fin k) ℤ) (x : Fin n → ℤ) (y : Fin k → ℤ) :
    recover D x y = some (restore D x y, affineCost n k (RestoreSize.inputSize D x y)) := by
  simp only [recover, affine_word, Option.bind_eq_bind, Option.bind, Option.pure_def,
    unpack_word _ _ (RestoreSize.coordinate D x y)]

theorem termCost_eq (w : ℕ) : termCost w = 8 * w^2 + 11 * w + 3 := by
  unfold termCost mulCost addCost doubleCost
  ring

theorem termCost_mono {a b : ℕ} (h : a ≤ b) : termCost a ≤ termCost b := by
  rw [termCost_eq, termCost_eq]
  gcongr

theorem recover_cost (D : Matrix (Fin n) (Fin k) ℤ) (x : Fin n → ℤ) (y : Fin k → ℤ) :
    let s := RestoreSize.inputSize D x y
    ∃ t, recover D x y = some (restore D x y, t) ∧
      t = n * k * (8 * s^2 + 11 * s + 3) ∧ t ≤ s^2 * (8 * s^2 + 11 * s + 3) := by
  intro s
  refine ⟨_, recover_spec D x y, ?_, ?_⟩
  · rw [affineCost, termCost_eq, ← mul_assoc]
  · have hn : n ≤ s := (RestoreSize.dimension_le x).trans (by unfold s RestoreSize.inputSize; omega)
    have hk : k ≤ s := (RestoreSize.dimension_le y).trans (by unfold s RestoreSize.inputSize; omega)
    change affineCost n k s ≤ _
    rw [affineCost, termCost_eq, ← mul_assoc, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hk)

theorem recover_feasible {m : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) ℚ) (b : Fin m → ℚ)
    (α : Fin (k + 1) → ℤ) (β : ℤ) (D : Matrix (Fin (k + 1)) (Fin k) ℤ)
    (x : Fin (k + 1) → ℤ) (y : Fin k → ℤ)
    (param : {z : Fin (k + 1) → ℤ | α ⬝ᵥ z = β} = Set.range (fun u ↦ x + D *ᵥ u))
    (hy : Int.cast ∘ y ∈ rational_matrix_polyhedron (A * D.map (Int.castRingHom ℚ))
      (fun i ↦ b i - (A *ᵥ fun j ↦ (x j : ℚ)) i)) :
    ∃ z, recover D x y = some (z, affineCost (k + 1) k (RestoreSize.inputSize D x y)) ∧
      Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∩ integer_hyperplane α (β : ℚ) :=
  ⟨_, recover_spec D x y, restore_spec A b α β D x param y hy⟩

end FlatnessBits.Binary
