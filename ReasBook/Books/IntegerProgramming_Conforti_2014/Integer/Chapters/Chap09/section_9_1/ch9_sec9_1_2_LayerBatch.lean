/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowTransform
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerOutput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MeasuredLevels

/-! Build the smaller systems on all divisible levels of a direction.
The transformation is shared. The bound charges every inspected level
and includes the stored translations and serialized child systems.
Endpoint rounding, enumeration and the final comparison are charged. -/
namespace FlatnessBits.LayerBatch
open BranchSearch Polynomial
open EncodingSize (integerVector)
variable {m n : ℕ}

abbrev Record (n : ℕ) := ℤ × (Fin (n + 1) → ℤ) × Bits

def mass : List (Record n) → ℕ
  | [] => 0
  | (j, z, xs) :: rest => EncodingSize.integer j + integerVector z + xs.length + mass rest

variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def record (j : ℤ) : Record n :=
  (j, c.origin j, system (c.childA A) (c.childb A b j))

def expected (js : List ℤ) : List (Record n) :=
  (js.filter (fun j ↦ decide (coefficientGcd c.d ∣ j))).map (record c A b)

def collect (g : ℕ) : List ℤ → Option (List (Record n) × ℕ)
  | [] => some ([], 0)
  | j :: rest => do
    let (ok, u) ← DividesWord.run g j
    if ok then
      let ((z, xs), v) ← LayerOutput.run c A b j
      let (ys, w) ← collect g rest
      return ((j, z, xs) :: ys, u + v + w)
    else
      let (ys, w) ← collect g rest
      return (ys, u + w)

theorem collected (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ} (c : Cut n)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (s : ℕ),
    rational_linear_system_encoding_size A b ≤ s → integerVector c.d ≤ s →
    (∀ i k, EncodingSize.integer (c.T i k) ≤ s) →
    ∀ js : List ℤ, (∀ j ∈ js, EncodingSize.integer j ≤ s) →
    ∃ t, collect c A b (coefficientGcd c.d).natAbs js = some (expected c A b js, t) ∧
      t + mass (expected c A b js) ≤ js.length * p.eval s := by
  obtain ⟨p, hp⟩ := DividesWord.certified
  obtain ⟨q, hq⟩ := LayerOutput.bounded n
  let r := p.comp (X + 1 + X) + q + X
  refine ⟨r, ?_⟩
  intro a C U v s hs hd ht js hj
  induction js with
  | nil => exact ⟨0, by simp [collect, expected], by simp [expected, mass]⟩
  | cons j js ih =>
    have hj' := hj j List.mem_cons_self
    obtain ⟨w, hw, bw⟩ := ih (fun k hk ↦ hj k (List.mem_cons_of_mem j hk))
    obtain ⟨u, hu, bu⟩ := hp (coefficientGcd C.d).natAbs j
    rw [OriginWords.sign] at hu
    have hcost : u ≤ p.eval (s + 1 + s) :=
      bu.trans (evalMono _ (Nat.add_le_add (Nat.add_le_add_right
        ((RowGcd.size _).trans hd) _) hj'))
    have hr : r.eval s = p.eval (s + 1 + s) + q.eval s + s := by
      simp only [r, eval_add, eval_comp, eval_X, eval_one]
    rw [List.length_cons, Nat.succ_mul]
    by_cases h : coefficientGcd C.d ∣ j
    · obtain ⟨v', hv, bv⟩ := hq C U v j s h hs hd hj' ht
      have he : expected C U v (j :: js) = record C U v j :: expected C U v js := by
        simp [expected, h]
      rw [he]
      refine ⟨u + v' + w, ?_, ?_⟩
      · simp only [collect, hu, Option.bind_eq_bind, Option.bind_some, decide_eq_true_eq,
          if_pos h, hv, hw, Option.pure_def, record]
      · rw [record, mass]
        omega
    · have he : expected C U v (j :: js) = expected C U v js := by simp [expected, h]
      rw [he]
      refine ⟨u + w, ?_, by omega⟩
      simp only [collect, hu, Option.bind_eq_bind, Option.bind_some, decide_eq_true_eq,
        if_neg h, hw, Option.pure_def]

def run (d : Fin (n + 1) → ℤ) (l u : ℚ) :
    Option ((Cut n × List (Record n)) × ℕ) := do
  let (cut, t) ← RowTransform.cut d l u
  let (g, v) ← RowGcd.run d
  let (js, e) ← MeasuredLevels.run l u
  let (ys, w) ← collect cut A b g js
  return ((cut, ys), t + v + w + e)

def size (d : Fin (n + 1) → ℤ) (l u : ℚ) :=
  rational_linear_system_encoding_size A b + integerVector d +
    max (EncodingSize.rational l) (EncodingSize.rational u)

noncomputable def allowance : Polynomial ℕ := X + RowAssembly.width

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (d : Fin (n + 1) → ℤ) (l u : ℚ),
    let c := makeCut d l u
    ∃ t, run A b d l u = some ((c, expected c A b c.levels), t) ∧
      t + RestoreSize.matrixSize c.T + mass (expected c A b c.levels) ≤
        (c.levels.length + 1) * p.eval (size A b d l u) := by
  obtain ⟨p, hp⟩ := RowTransform.certified
  obtain ⟨q, hq⟩ := RowGcd.certified
  obtain ⟨r, hr⟩ := collected n
  obtain ⟨z, hz⟩ := MeasuredLevels.certified
  refine ⟨p + q + r.comp allowance + z, ?_⟩
  intro a U v d l u c
  let s := size U v d l u
  have hd : integerVector d ≤ s := by unfold s size; omega
  have hs : s ≤ allowance.eval s := by rw [allowance, eval_add, eval_X]; omega
  have ht (i k) : EncodingSize.integer (c.T i k) ≤ allowance.eval s := by
    rw [allowance, eval_add, eval_X]
    exact ((NormalForm.transform_size d i k).trans (RowAssembly.wide d hd)).trans
      (Nat.le_add_left _ _)
  have hj (j) (h : j ∈ c.levels) : EncodingSize.integer j ≤ allowance.eval s :=
    (Levels.size (l := l) (u := u) h).trans ((Nat.le_add_left _ _).trans hs)
  obtain ⟨t, et, bt⟩ := hp d
  obtain ⟨k, ek, bk⟩ := hq d
  obtain ⟨w, ew, bw⟩ := hr c U v (allowance.eval s)
    (le_trans (by unfold s size; omega) hs) (hd.trans hs) ht _ hj
  change collect c U v (coefficientGcd d).natAbs c.levels = _ at ew
  have ec : RowTransform.cut d l u = some (c, t) := by rw [RowTransform.cut, et]; rfl
  obtain ⟨e, ee, be⟩ := hz l u
  change MeasuredLevels.run l u = some (c.levels, e) at ee
  have be' : e ≤ (c.levels.length + 1) * z.eval s :=
    be.trans (Nat.mul_le_mul_left _ (evalMono _ (Nat.le_add_left _ _)))
  refine ⟨t + k + w + e, ?_, ?_⟩
  · simp only [run, ec, Option.bind_eq_bind, Option.bind_some, ek, ee, ew, Option.pure_def]
  · have bt' : t + RestoreSize.matrixSize c.T ≤ p.eval s := bt.trans (evalMono p hd)
    have bk' := bk.trans (evalMono q hd)
    change _ ≤ (c.levels.length + 1) * (p + q + r.comp allowance + z).eval s
    rw [eval_add, Nat.mul_add, eval_add, eval_add, eval_comp, Nat.succ_mul]
    have hi := Nat.mul_le_mul_left c.levels.length
      (Nat.le_add_left (r.eval (allowance.eval s)) (p.eval s + q.eval s))
    omega

end FlatnessBits.LayerBatch
