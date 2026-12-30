/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_TransformSize

/-! Each column is computed by bit-program multiplication and addition.
The instruction subtotal excludes arranging lifted entries, constructing and
decoding words, and assembling the columns on the host. -/
namespace FlatnessBits.LiftProduct
open Polynomial Binary
variable {d n p : ℕ}

def product (D E : Matrix (Fin d) (Fin d) ℤ) : Option (Matrix (Fin d) (Fin d) ℤ × ℕ) := do
  let (cs,t) ← FractionValue.tabulate d (fun j ↦ recover D 0 (E.col j))
  return (Matrix.of (fun i j ↦ cs j i), t)

def cost (D E : Matrix (Fin d) (Fin d) ℤ) : ℕ :=
  ∑ j, affineCost d d (RestoreSize.inputSize D 0 (E.col j))

theorem execution (D E : Matrix (Fin d) (Fin d) ℤ) :
    product D E = some (D * E, cost D E) := by
  have h := FractionValue.tabulate_spec d (fun j ↦ recover D 0 (E.col j))
    (fun j ↦ restore D 0 (E.col j)) (fun j ↦ affineCost d d (RestoreSize.inputSize D 0 (E.col j)))
    (fun j ↦ recover_spec D 0 (E.col j))
  have e : Matrix.of (fun i j ↦ restore D 0 (E.col j) i) = D * E := by
    ext i j
    simp only [Matrix.of_apply,restore,zero_add]
    rfl
  simp only [product,h,Option.bind_eq_bind,Option.bind_some,e]
  rfl

private theorem sum_bound (f : Fin d → ℕ) (s : ℕ) (hd : d ≤ s)
    (h : ∀ i, f i ≤ p) : ∑ i, f i ≤ s*p := by
  calc
    _ ≤ ∑ _ : Fin d, p := Finset.sum_le_sum fun i _ ↦ h i
    _ = d*p := by simp
    _ ≤ s*p := Nat.mul_le_mul_right _ hd

def width (s : ℕ) := s*(s*s) + s*s + s*s

private theorem fitted (D E : Matrix (Fin d) (Fin d) ℤ) (s : ℕ) (hd : d ≤ s)
    (hp : 1 ≤ s) (ha : ∀ i j, EncodingSize.integer (D i j) ≤ s)
    (hb : ∀ i j, EncodingSize.integer (E i j) ≤ s) (j : Fin d) :
    RestoreSize.inputSize D 0 (E.col j) ≤ width s := by
  unfold RestoreSize.inputSize RestoreSize.matrixSize width EncodingSize.integerVector
  refine Nat.add_le_add (Nat.add_le_add (sum_bound _ s hd ?_) (sum_bound _ s hd ?_))
    (sum_bound _ s hd (fun i ↦ hb i j))
  · exact fun i ↦ sum_bound _ s hd (ha i)
  · exact fun _ ↦ hp

noncomputable def limit : Polynomial ℕ :=
  let w := X*(X*X) + X*X + X*X
  X*(X*(X*(8*w^2 + 11*w + 3)))

theorem bound (D E : Matrix (Fin d) (Fin d) ℤ) (s : ℕ) (hd : d ≤ s)
    (hp : 1 ≤ s) (ha : ∀ i j, EncodingSize.integer (D i j) ≤ s)
    (hb : ∀ i j, EncodingSize.integer (E i j) ≤ s) : cost D E ≤ limit.eval s := by
  simp only [limit,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
  rw [← show termCost (width s) = 8*(s*(s*s)+s*s+s*s)^2+11*(s*(s*s)+s*s+s*s)+3 from
    termCost_eq _]
  exact sum_bound _ s hd fun j ↦ Nat.mul_le_mul hd (Nat.mul_le_mul hd
    (termCost_mono (fitted D E s hd hp ha hb j)))

private theorem tail_length (B : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, EncodingSize.integer (B i j) ≤ p) (hp : 2 ≤ p)
    (i j : Fin (n + 1)) : EncodingSize.integer (liftTailMatrix B i j) ≤ p := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [liftTailMatrix, Fin.cons_zero, Fin.cons_succ] <;>
    first | exact h _ _ | exact hp | exact le_trans (by decide : EncodingSize.integer 0 ≤ 2) hp

private theorem head_length (B : Matrix (Fin 2) (Fin 2) ℤ)
    (h : ∀ i j, EncodingSize.integer (B i j) ≤ p) (hp : 2 ≤ p)
    (i j : Fin (n + 2)) : EncodingSize.integer (liftHeadMatrix B i j) ≤ p := by
  have aux (i : Fin (n + 2)) : i = 0 ∨ i = 1 ∨ ∃ k : Fin n, i = k.succ.succ := by
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => exact .inr (.inl rfl)
      | succ k => exact .inr (.inr ⟨k,rfl⟩)
  rcases aux i with rfl|rfl|⟨k,rfl⟩ <;>
    rcases aux j with rfl|rfl|⟨t,rfl⟩ <;>
    simp only [liftHeadMatrix, Fin.cons_one, Fin.cons_zero, Fin.cons_succ] <;>
    first
    | exact h _ _
    | exact le_trans (by decide : EncodingSize.integer 0 ≤ 2) hp
    | split <;> first | exact hp | exact le_trans (by decide : EncodingSize.integer 0 ≤ 2) hp

def run {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Option (Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ × ℕ) :=
  product (liftTailMatrix A) (liftHeadMatrix B)

theorem uniform : ∃ p : Polynomial ℕ, ∀ {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) (s : ℕ),
    n+2 ≤ s → (∀ i j, EncodingSize.integer (A i j) ≤ s) →
    (∀ i j, EncodingSize.integer (B i j) ≤ s) →
    ∃ t, run A B = some (liftTailMatrix A * liftHeadMatrix (n := n) B, t) ∧ t ≤ p.eval s := by
  refine ⟨limit,?_⟩
  intro n A B s hn ha hb
  exact ⟨_,execution _ _,bound _ _ s hn (by omega)
    (tail_length A ha (by omega)) (head_length B hb (by omega))⟩

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) (s : ℕ),
    (∀ i j, EncodingSize.integer (A i j) ≤ s) →
    (∀ i j, EncodingSize.integer (B i j) ≤ s) →
    ∃ t, run A B = some (liftTailMatrix A * liftHeadMatrix (n := n) B,t) ∧ t ≤ p.eval s := by
  obtain ⟨p,hp⟩ := uniform
  refine ⟨p.comp (X+C (n + 2)),?_⟩
  intro A B s ha hb
  rw [eval_comp,eval_add,eval_X,eval_C]
  exact hp A B (s+(n + 2)) (by omega) (fun i j ↦ (ha i j).trans (by omega))
    (fun i j ↦ (hb i j).trans (by omega))

end FlatnessBits.LiftProduct
