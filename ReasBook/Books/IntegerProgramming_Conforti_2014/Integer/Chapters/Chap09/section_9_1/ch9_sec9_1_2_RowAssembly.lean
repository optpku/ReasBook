/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OriginWords

/-! Assemble the row transformation used in (9.9). All trailing rows
are bounded by the *same* original input length. The recurrence is
additive even when the dimension varies. -/
namespace FlatnessBits.RowAssembly
open Polynomial NormalForm
open EncodingSize (integerVector)

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev PairStep := ℤ → ℤ → Option (Square 2 × ℕ)
abbrev LiftStep := {n : ℕ} → Square (n + 1) → Square 2 → Option (Square (n + 2) × ℕ)

def head (d : Fin 1 → ℤ) : Option (Square 1 × ℕ) := do
  let ([ok], t) ← SignBit.test (Binary.word (EncodingSize.integer (d 0)) (d 0)) | none
  return ((fun _ _ ↦ if ok then 1 else -1), t)

theorem head_spec (d : Fin 1 → ℤ) :
    head d = some (transform d, EncodingSize.integer (d 0) + 3) := by
  simp only [head, SignBit.test_word _ _ le_rfl, Option.bind_eq_bind, Option.bind_some,
    decide_eq_true_eq, Option.pure_def, transform]

def assemble (step : PairStep) (lift : LiftStep) :
    {n : ℕ} → (Fin n → ℤ) → Option (Square n × ℕ)
  | 0, _ => some (1, 0)
  | 1, d => head d
  | _ + 2, d => do
    let ds := Fin.tail d
    let (A, t) ← assemble step lift ds
    let (g, u) ← RowGcd.run ds
    let (B, v) ← step (d 0) g
    let (M, w) ← lift A B
    return (M, t + u + v + w)

noncomputable def width : Polynomial ℕ := (X + 1) * (X + X + 2)

theorem wide {n s : ℕ} (d : Fin n → ℤ) (h : integerVector d ≤ s) :
    transformBound n (integerVector d) ≤ width.eval s := by
  have hn := (RestoreSize.dimension_le d).trans h
  simp only [transformBound, width, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  gcongr

theorem input_le (s : ℕ) : s ≤ width.eval s := by
  simp only [width, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  exact (Nat.le_add_right s (s + 2)).trans (by
    rw [← Nat.add_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

def Pairs (step : PairStep) (p : Polynomial ℕ) : Prop :=
  ∀ x y, ∃ t, step x y = some (pair x y, t) ∧
    t ≤ p.eval (EncodingSize.integer x + EncodingSize.integer y)

def Lifts (lift : LiftStep) (q : Polynomial ℕ) : Prop :=
  ∀ {n : ℕ} (A : Square (n + 1)) (B : Square 2) (s : ℕ), n + 2 ≤ s →
    (∀ i j, EncodingSize.integer (A i j) ≤ s) → (∀ i j, EncodingSize.integer (B i j) ≤ s) →
      ∃ t, lift A B = some (liftTailMatrix A * liftHeadMatrix (n := n) B, t) ∧ t ≤ q.eval s

theorem execution (step : PairStep) (lift : LiftStep) {p q : Polynomial ℕ}
    (hp : Pairs step p) (hq : Lifts lift q) :
    ∃ r : Polynomial ℕ, ∀ {n : ℕ} (d : Fin n → ℤ) (s : ℕ), integerVector d ≤ s →
      ∃ t, assemble step lift d = some (transform d, t) ∧ t ≤ n * r.eval s := by
  obtain ⟨g, hg⟩ := RowGcd.certified
  refine ⟨X + 3 + g + p + q.comp width, ?_⟩
  intro n d s hs
  induction n with
  | zero => exact ⟨0, by rw [assemble, transform], Nat.zero_le _⟩
  | succ n ih =>
    cases n with
    | zero =>
      have he := (RestoreSize.entry_size d 0).trans hs
      refine ⟨_, head_spec d, ?_⟩
      simp only [eval_add, eval_X, eval_ofNat]
      omega
    | succ n =>
      let ds := Fin.tail d
      have ht : integerVector ds ≤ s := (RowGcd.tail_le d).trans hs
      have ha : EncodingSize.integer (d 0) + EncodingSize.integer (coefficientGcd ds) ≤ s := by
        refine (Nat.add_le_add_left (gcd_size ds) _).trans ?_
        rw [EncodingSize.integerVector_eq_sum, Fin.sum_univ_succ] at hs
        exact hs
      obtain ⟨t, et, bt⟩ := ih ds ht
      obtain ⟨u, eu, bu⟩ := hg ds
      obtain ⟨v, ev, bv⟩ := hp (d 0) (coefficientGcd ds)
      obtain ⟨w, ew, bw⟩ := hq (transform ds) (pair (d 0) (coefficientGcd ds)) (width.eval s)
        (((RestoreSize.dimension_le d).trans hs).trans (input_le s))
        (fun i j ↦ (transform_size ds i j).trans (wide ds ht))
        (fun i j ↦ ((pair_size_linear _ _ i j).trans ha).trans (input_le s))
      refine ⟨t + u + v + w, ?_, ?_⟩
      · rw [assemble, transform]
        simp only [ds] at et eu ev ew
        simp only [et, eu, Option.bind_eq_bind, Option.bind_some, OriginWords.sign, ev, ew,
          Option.pure_def]
      · have b₁ := bu.trans (evalMono g ht)
        have b₂ := bv.trans (evalMono p ha)
        rw [Nat.succ_mul]
        rw [Nat.add_assoc t u v, Nat.add_assoc t]
        apply Nat.add_le_add bt
        simp only [eval_add, eval_comp]
        omega

theorem polynomial (step : PairStep) (lift : LiftStep) {p q : Polynomial ℕ}
    (hp : Pairs step p) (hq : Lifts lift q) :
    ∃ r : Polynomial ℕ, ∀ {n : ℕ} (d : Fin n → ℤ),
      ∃ t, assemble step lift d = some (transform d, t) ∧
        t + RestoreSize.matrixSize (transform d) ≤ r.eval (integerVector d) := by
  obtain ⟨r, hr⟩ := execution step lift hp hq
  refine ⟨X * r + X * (X * width), ?_⟩
  intro n d
  obtain ⟨t, ht, hb⟩ := hr d _ le_rfl
  have hn := RestoreSize.dimension_le d
  refine ⟨t, ht, ?_⟩
  rw [eval_add, eval_mul, eval_mul, eval_mul, eval_X]
  exact Nat.add_le_add (hb.trans (Nat.mul_le_mul_right _ hn))
    ((transform_total d).trans (Nat.mul_le_mul hn (Nat.mul_le_mul hn (wide d le_rfl))))

end FlatnessBits.RowAssembly
