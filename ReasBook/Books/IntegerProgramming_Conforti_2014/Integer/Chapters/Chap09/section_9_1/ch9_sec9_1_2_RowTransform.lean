/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowAssembly
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PairWords
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiftProduct

/-! The executed (9.9) coordinate transformation, for any number of
columns. Both the instruction subtotal and the retained matrix have
a joint polynomial bound in the integer row length. -/
namespace FlatnessBits.RowTransform
open Polynomial BranchSearch RowAssembly
open scoped Matrix
variable {n : ℕ}

def run (d : Fin n → ℤ) := assemble PairWords.run LiftProduct.run d

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (d : Fin n → ℤ),
    ∃ t, run d = some (NormalForm.transform d, t) ∧
      t + RestoreSize.matrixSize (NormalForm.transform d) ≤ p.eval (EncodingSize.integerVector d) := by
  obtain ⟨p, hp⟩ := PairWords.certified
  obtain ⟨q, hq⟩ := LiftProduct.uniform
  exact polynomial PairWords.run LiftProduct.run (p := p) (q := q) hp hq

theorem correct (d : Fin n → ℤ) {T : Square n} {t : ℕ} (h : run d = some (T, t)) :
    IsUnit T.det ∧ d ᵥ* T = coefficientGcdNormalFormRow d := by
  obtain ⟨_, hp⟩ := certified
  obtain ⟨_, ht, _⟩ := hp d
  have he := (Prod.mk.inj (Option.some.inj (h.symm.trans ht))).1
  rw [he]
  exact NormalForm.transform_spec d

def cut (d : Fin (n + 1) → ℤ) (lo hi : ℚ) : Option (Cut n × ℕ) := do
  let (T, t) ← run d
  return (⟨d, lo, hi, T⟩, t)

theorem cut_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (d : Fin (n + 1) → ℤ) (lo hi : ℚ),
    ∃ t, cut d lo hi = some (makeCut d lo hi, t) ∧ t ≤ p.eval (EncodingSize.integerVector d) := by
  obtain ⟨p, hp⟩ := certified
  refine ⟨p, ?_⟩
  intro k d lo hi
  obtain ⟨t, ht, hb⟩ := hp d
  refine ⟨t, ?_, (Nat.le_add_right _ _).trans hb⟩
  rw [cut, ht]
  rfl

def translation (d : Fin (n + 1) → ℤ) (l : ℚ) (j : ℤ) :
    Option ((Cut n × (Fin (n + 1) → ℤ)) × ℕ) := do
  let (c, t) ← cut d l l
  let (z, u) ← OriginWords.run c j
  return ((c, z), t + u)

theorem selected (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (i : Fin m) (l : ℚ) (j : ℤ),
    Projection.extrema A b (FixedProjection.direction A i) = some (l, l) →
    FixedLayer.level (FixedProjection.direction A i) l = some j →
    let d := FixedProjection.direction A i
    let c := makeCut d l l
    ∃ t, translation d l j = some ((c, c.origin j), t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := cut_bound
  obtain ⟨q, hq⟩ := OriginWords.selected n
  refine ⟨p.comp (Binary.decisionPoly (n + 1) 0) + q, ?_⟩
  intro m A b i l j he hj d c
  obtain ⟨t, ht, bt⟩ := hp d l l
  obtain ⟨u, hu, bu⟩ := hq A b i l j he hj
  change OriginWords.run (makeCut d l l) j = _ at hu
  refine ⟨t + u, ?_, ?_⟩
  · rw [translation, ht]
    simp only [Option.bind_eq_bind, Option.bind_some, hu, Option.pure_def]
    rfl
  · rw [eval_add, eval_comp]
    exact Nat.add_le_add (bt.trans (evalMono p (FixedProjection.length A b i))) bu

end FlatnessBits.RowTransform
