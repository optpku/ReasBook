/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildArithmetic
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OriginWords

/-! On a divisible layer, pass the computed translation to the child
arithmetic and emit its returned system. Count all three instruction
subtotals. Choosing the layer, building the change of coordinates, host
word preparation, decoding, table assembly and control remain external. -/
namespace FlatnessBits.LayerOutput
open BranchSearch Polynomial
variable {m n : ℕ}

def run (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (j : ℤ) :
    Option (((Fin (n + 1) → ℤ) × Bits) × ℕ) := do
  let (z,t) ← OriginWords.run c j
  let ((D,v),u) ← ChildArithmetic.fromOrigin c A b z
  let (xs,w) ← EmitSystem.run ⟨m,n,D,v⟩
  return ((z,xs),t+u+w)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem execution (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (j : ℤ)
    {t w : ℕ} (ht : OriginWords.run c j = some (c.origin j, t))
    (hw : ChildBits.encode c A b j = some (system (c.childA A) (c.childb A b j), w)) :
    run c A b j = some ((c.origin j,system (c.childA A) (c.childb A b j)),
      t + ChildArithmetic.cost c A b j + w) := by
  unfold run
  refine feed ht ?_
  refine feed (ChildArithmetic.execution c A b j) ?_
  exact feed hw rfl

noncomputable def sizeBound (n : ℕ) : Polynomial ℕ :=
  X + C (n+1) * (C n * X + (X+X))

noncomputable def outputBound (n : ℕ) : Polynomial ℕ :=
  31 * (5 * (4 * X^2 + 8 * X) + C (2*n.size) + 2)

theorem output_eval (n r : ℕ) : (outputBound n).eval r = 31 * ChildBits.limit n r := by
  simp only [outputBound,ChildBits.limit,eval_add,eval_mul,eval_ofNat,eval_pow,eval_X,eval_C]

theorem bounded (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ} (c : Cut n)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (j : ℤ) (s : ℕ),
    coefficientGcd c.d ∣ j → rational_linear_system_encoding_size A b ≤ s →
    EncodingSize.integerVector c.d ≤ s → EncodingSize.integer j ≤ s →
    (∀ i k, EncodingSize.integer (c.T i k) ≤ s) →
    ∃ t, run c A b j = some ((c.origin j, system (c.childA A) (c.childb A b j)), t) ∧
      t + EncodingSize.integerVector (c.origin j) +
        (system (c.childA A) (c.childb A b j)).length ≤ p.eval s := by
  obtain ⟨p,hp⟩ := OriginWords.bounded n
  let q := sizeBound n
  refine ⟨p + ChildArithmetic.budget.comp q + q + (outputBound n).comp q,?_⟩
  intro m c A b j s hd hs hD hj hT
  obtain ⟨t,ht,ht'⟩ := hp c j s hd hD hj (fun i ↦ hT i 0)
  obtain ⟨w,hw,hw'⟩ := ChildBits.certified c A b j
  have hq : ReducedSize.inputSize A b c.D (c.origin j) ≤ q.eval s := by
    simp only [q,sizeBound,eval_add,eval_mul,eval_X,eval_C,ReducedSize.inputSize]
    rw [Nat.add_assoc (rational_linear_system_encoding_size A b)]
    exact Nat.add_le_add hs ((c.retained_size j hT hd).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hj _) _)))
  have hz : EncodingSize.integerVector (c.origin j) ≤ q.eval s :=
    (Nat.le_add_left _ _).trans hq
  have hu := (ChildArithmetic.bound c A b j).trans (evalMono _ hq)
  rw [← output_eval] at hw'
  have he := hw'.trans (evalMono _ hq)
  refine ⟨_,execution c A b j ht hw,?_⟩
  rw [eval_add,eval_add,eval_add,eval_comp,eval_comp]
  omega

end FlatnessBits.LayerOutput
