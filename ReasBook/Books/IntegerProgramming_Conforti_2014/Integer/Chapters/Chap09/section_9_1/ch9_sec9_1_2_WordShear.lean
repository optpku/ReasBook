/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalOrthogonal
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WidthEnergy

/-! One integral column update with a supplied integer coefficient.
Negation is a word multiplication by minus one. The subtotal counts the
arithmetic on all rows, excluding host control, copying and conversion. -/
namespace FlatnessBits.WordShear
open Conforti96 Binary Polynomial RestoreSize
variable {n : ℕ} (U : Change n) (j k : Fin n) (q : ℤ)

def width (x y a : ℤ) :=
  EncodingSize.integer x + (EncodingSize.integer a + EncodingSize.integer y)

def row (x y a : ℤ) : Option (ℤ × ℕ) := do
  let w := width x y a
  let (b, t) ← multiply (word w (-1)) (word w a)
  let (v, s) ← multiply b (word w y)
  let (u, r) ← add (word w x) v
  return (decode u, t + (s + r))

def ticks (w : ℕ) := mulCost w + termCost w

theorem fits (x y a : ℤ) : EncodingSize.integer (x + -a * y) ≤ width x y a := by
  have h : EncodingSize.integer (-a) = EncodingSize.integer a := by
    simp [EncodingSize.integer_eq]
  refine (integer_add x _).trans (Nat.add_le_add (le_refl _) ?_)
  rw [← h]
  exact integer_mul _ _

theorem row_spec (x y a : ℤ) :
    row x y a = some (x + -a * y, ticks (width x y a)) := by
  simp only [row, multiply_word, neg_one_mul, add_word, Option.bind_eq_bind,
    Option.bind_some, decode_word _ _ (fits x y a), ticks, termCost, Option.pure_def]

def run : Option (Change n × ℕ) := do
  if k < j then
    let (v, t) ← FractionValue.tabulate n fun i ↦ row (U i j) (U i k) q
    return (Matrix.of (fun i l ↦ if l = j then v i else U i l), t)
  else none

def cost := ∑ i, ticks (width (U i j) (U i k) q)

theorem execution (h : k < j) :
    run U j k q = some (U * Matrix.transvection k j (-q), cost U j k q) := by
  have ht := FractionValue.tabulate_spec n (fun i ↦ row (U i j) (U i k) q)
    (fun i ↦ U i j + -q * U i k) (fun i ↦ ticks (width (U i j) (U i k) q))
    (fun i ↦ row_spec _ _ _)
  have he : Matrix.of (fun i l ↦ if l = j then U i j + -q * U i k else U i l) =
      U * Matrix.transvection k j (-q) := by
    ext i l
    by_cases hl : l = j
    · subst l
      simp
    · simp [hl]
  simp only [run, if_pos h, ht, Option.bind_eq_bind, Option.bind_some, he, cost,
    Option.pure_def]

def size := matrixSize U + EncodingSize.integer q

theorem width_bound (i : Fin n) : width (U i j) (U i k) q ≤ 2 * size U q := by
  have h (l : Fin n) := (entry_size (U i) l).trans (row_size U i)
  have := h j
  have := h k
  unfold size width
  omega

theorem output_bound :
    matrixSize (U * Matrix.transvection k j (-q)) ≤ n * (n * (2 * size U q)) := by
  have he (i l : Fin n) :
      EncodingSize.integer ((U * Matrix.transvection k j (-q)) i l) ≤ 2 * size U q := by
    by_cases hl : l = j
    · subst l
      rw [Matrix.mul_transvection_apply_same]
      exact (fits _ _ _).trans (width_bound U j k q i)
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hl]
      have := (entry_size (U i) l).trans (row_size U i)
      unfold size
      omega
  calc
    _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, 2 * size U q :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ he i l
    _ = _ := by simp

noncomputable def envelope : Polynomial ℕ :=
  X * (2 * (8 * (2 * X)^2 + 11 * (2 * X) + 3)) + X * (X * (2 * X))

theorem bound :
    cost U j k q + matrixSize (U * Matrix.transvection k j (-q)) ≤
      envelope.eval (size U q) := by
  have hn := (WidthEnergy.arity (U j)).trans ((row_size U j).trans
    (show matrixSize U ≤ size U q from Nat.le_add_right _ _))
  simp only [envelope, eval_add, eval_mul, eval_X, eval_pow, eval_ofNat, ← termCost_eq]
  refine Nat.add_le_add ?_ ((output_bound U j k q).trans ?_)
  · calc
      _ ≤ ∑ _i : Fin n, 2 * termCost (2 * size U q) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [two_mul]
        have ht := termCost_mono (width_bound U j k q i)
        exact Nat.add_le_add ((Nat.le_add_right _ _).trans ht) ht
      _ = n * (2 * termCost (2 * size U q)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hn
  · exact Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hn)

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (U : Change n) (j k : Fin n) (q : ℤ),
    k < j → ∃ t, run U j k q = some (U * Matrix.transvection k j (-q), t) ∧
      t + matrixSize (U * Matrix.transvection k j (-q)) ≤
        p.eval (matrixSize U + EncodingSize.integer q) :=
  ⟨envelope, fun {_} U j k q h ↦ ⟨cost U j k q, execution U j k q h, bound U j k q⟩⟩

end FlatnessBits.WordShear
