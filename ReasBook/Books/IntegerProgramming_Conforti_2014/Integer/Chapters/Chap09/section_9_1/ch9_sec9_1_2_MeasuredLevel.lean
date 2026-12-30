/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegralLevel
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowGcd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DividesWord
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedProjection

/-! The branch is chosen from the three machine results. Fractional
levels are rejected before computing a row gcd or taking a remainder. -/
namespace FlatnessBits.MeasuredLevel
open Polynomial EncodingSize
variable {n : ℕ}

def run (d : Fin (n + 1) → ℤ) (l : ℚ) : Option (Option ℤ × ℕ) := do
  let (ok, t) ← IntegralLevel.check l
  if !ok then return (none, t)
  let (g, u) ← RowGcd.run d
  let (b, v) ← DividesWord.run g l.num
  return ((if b then some l.num else none), t + u + v)

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (d : Fin (n + 1) → ℤ) (l : ℚ),
    ∃ t, run d l = some (FixedLayer.level d l, t) ∧
      t ≤ p.eval (integerVector d + EncodingSize.rational l) := by
  obtain ⟨p, hp⟩ := RowGcd.certified
  obtain ⟨q, hq⟩ := DividesWord.certified
  refine ⟨10 * X + 9 + p + q.comp (X + 1), ?_⟩
  intro k d l
  obtain ⟨t, ht, hb⟩ := IntegralLevel.linear l
  simp only [eval_add, eval_mul, eval_X, eval_ofNat, eval_comp, eval_one]
  by_cases h : l.den = 1
  · obtain ⟨u, hu, bu⟩ := hp d
    obtain ⟨v, hv, bv⟩ := hq (coefficientGcd d).natAbs l.num
    refine ⟨t + u + v, ?_, Nat.add_le_add (Nat.add_le_add (by omega)
      (bu.trans (evalMono p (Nat.le_add_right _ _)))) (bv.trans (evalMono q ?_))⟩
    · simp only [run, ht, h, decide_true, Option.bind_eq_bind, Option.bind_some,
        Bool.not_true, Bool.false_eq_true, if_false, hu, hv, decide_eq_true_eq,
        Option.pure_def, IntegralLevel.integral d l h]
    · have := RowGcd.size d
      rw [integer_eq, rational_eq]
      omega
  · refine ⟨t, ?_, by omega⟩
    simp [run, ht, h, IntegralLevel.fractional d l h]

def read (n : ℕ) (d : Fin (n + 1) → ℤ) (xs : Bits) :
    Option ((ℚ × Option ℤ) × ℕ) := do
  let (l, t) ← FixedProjection.read n d xs
  let (a, u) ← run d l
  return ((l, a), t + u)

open BranchSearch Binary

theorem selected (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (i : Fin m),
    scan A b = some i → ∃ l t,
      read n (FixedProjection.direction A i) (system A b) =
        some ((l, FixedLayer.level (FixedProjection.direction A i) l), t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) ∧
      FixedProjection.direction A i ≠ 0 ∧
      Projection.extrema A b (FixedProjection.direction A i) = some (l, l) := by
  obtain ⟨p, hp⟩ := FixedProjection.selected n
  obtain ⟨q, hq⟩ := certified
  refine ⟨p + q.comp (decisionPoly (n + 1) 0 + layerPoly (n + 1) 0), ?_⟩
  intro m A b i hi
  obtain ⟨l, t, ht, hb, hd, he⟩ := hp A b i hi
  obtain ⟨u, hu, bu⟩ := hq (FixedProjection.direction A i) l
  refine ⟨l, t + u, ?_, ?_, hd, he⟩
  · simp only [read, ht, Option.bind_eq_bind, Option.bind_some, hu, Option.pure_def]
  · rw [eval_add, eval_comp, eval_add]
    have hdir := FixedProjection.length A b i
    refine Nat.add_le_add hb (bu.trans (evalMono _ (Nat.add_le_add hdir ?_)))
    have hl := Projection.extrema_size A b _ he
    rw [max_self] at hl
    apply hl.trans
    simp only [Projection.bound, layerPoly, eval_add, eval_mul, eval_C, eval_X, eval_one]
    gcongr

end FlatnessBits.MeasuredLevel
