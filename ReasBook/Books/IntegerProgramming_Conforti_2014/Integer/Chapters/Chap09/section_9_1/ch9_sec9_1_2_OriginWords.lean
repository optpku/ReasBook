/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MeasuredLevel
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedQuotient

/-! The translation in (9.9). On a divisible layer the reduced rational
quotient has denominator one, including for a negative layer. Multiply
its numerator by each entry in the first column on signed words. -/
namespace FlatnessBits.OriginWords
open Polynomial BranchSearch Binary
open EncodingSize (integerVector)
variable {n : ℕ}

def width (x y : ℤ) := EncodingSize.integer x + EncodingSize.integer y

def product (x y : ℤ) : Option (ℤ × ℕ) := do
  let w := width x y
  let (v, t) ← multiply (word w x) (word w y)
  return (decode v, t)

theorem product_spec (x y : ℤ) :
    product x y = some (x * y, mulCost (width x y)) := by
  simp only [product, multiply_word, Option.bind_eq_bind, Option.bind_some,
    decode_word _ _ (RestoreSize.integer_mul x y), Option.pure_def, width]

theorem sign (d : Fin (n + 1) → ℤ) : ((coefficientGcd d).natAbs : ℤ) = coefficientGcd d := by
  have h := coefficientGcd_cons (d 0) (Fin.tail d)
  rw [Fin.cons_self_tail] at h
  rw [h, Int.natAbs_natCast]

def run (c : Cut n) (j : ℤ) : Option ((Fin (n + 1) → ℤ) × ℕ) := do
  let (g, t) ← RowGcd.run c.d
  let (q, u) ← ReducedQuotient.run j g
  let (v, w) ← FractionValue.tabulate (n + 1) fun i ↦ product q.num (c.T i 0)
  return (v, t + u + w)

theorem execution (c : Cut n) (j : ℤ) (hd : coefficientGcd c.d ∣ j)
    {t : ℕ} (ht : RowGcd.run c.d = some ((coefficientGcd c.d).natAbs, t)) :
    run c j = some (c.origin j, t + ReducedQuotient.cost j (coefficientGcd c.d) +
      ∑ i, mulCost (width (j / coefficientGcd c.d) (c.T i 0))) := by
  have hg : ((coefficientGcd c.d).natAbs : ℚ) = (coefficientGcd c.d : ℚ) := by
    rw [← Int.cast_natCast, sign]
  have hq := ReducedQuotient.execution j (coefficientGcd c.d)
  rw [← Rat.intCast_div _ _ hd] at hq
  have hv := FractionValue.tabulate_spec (n + 1)
    (fun i ↦ product (j / coefficientGcd c.d) (c.T i 0)) (c.origin j)
    (fun i ↦ mulCost (width (j / coefficientGcd c.d) (c.T i 0)))
    (fun i ↦ product_spec _ _)
  simp only [run, ht, Option.bind_eq_bind, Option.bind_some, hg, hq,
    Rat.num_intCast, hv, Option.pure_def]

theorem bounded (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (c : Cut n) (j : ℤ) (s : ℕ),
    coefficientGcd c.d ∣ j → integerVector c.d ≤ s → EncodingSize.integer j ≤ s →
    (∀ i, EncodingSize.integer (c.T i 0) ≤ s) →
    ∃ t, run c j = some (c.origin j, t) ∧ t ≤ p.eval s := by
  obtain ⟨p, hp⟩ := RowGcd.certified
  obtain ⟨q, hq⟩ := ReducedQuotient.polynomial
  refine ⟨p + q.comp (X + 2) + C (n + 1) * (8 * (2 * X) ^ 2 + 11 * (2 * X) + 3), ?_⟩
  intro c j s hd hd' hj hT
  obtain ⟨t, ht, hb⟩ := hp c.d
  refine ⟨_, execution c j hd ht, ?_⟩
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_comp, eval_ofNat]
  refine Nat.add_le_add (Nat.add_le_add (hb.trans (evalMono _ hd')) (hq _ _ _ ?_ ?_)) ?_
  · rw [EncodingSize.integer_eq] at hj
    simp only [EncodingSize.rational_eq, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
    omega
  · have := RowGcd.size c.d
    simp only [EncodingSize.rational_eq, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
    omega
  · rw [← termCost_eq]
    calc
      _ ≤ ∑ _i : Fin (n + 1), termCost (2 * s) := by
        refine Finset.sum_le_sum fun i _ ↦ (Nat.le_add_right _ _).trans (termCost_mono ?_)
        unfold width
        have := c.quotient_size j hd
        have := hT i
        omega
      _ = _ := by simp

theorem selected (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (i : Fin m) (l : ℚ) (j : ℤ),
    Projection.extrema A b (FixedProjection.direction A i) = some (l, l) →
    FixedLayer.level (FixedProjection.direction A i) l = some j →
    let c := makeCut (FixedProjection.direction A i) l l
    ∃ t, run c j = some (c.origin j, t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := bounded n
  refine ⟨p.comp (decisionPoly (n + 1) 0 + layerPoly (n + 1) 0 + entryPoly (n + 1) 0), ?_⟩
  intro m A b i l j he hj c
  let L := rational_linear_system_encoding_size A b
  have hdir := FixedProjection.length A b i
  obtain ⟨hm, hd⟩ := (FixedLayer.level_spec _ _).mp hj
  have hk : EncodingSize.integer j ≤ (layerPoly (n + 1) 0).eval L := by
    apply ((Levels.size hm).trans (Projection.extrema_size A b _ he)).trans
    simp only [Projection.bound, layerPoly, L, eval_add, eval_mul, eval_C, eval_X, eval_one]
    gcongr
  rw [eval_comp, eval_add, eval_add]
  apply hp c j _ hd
  · exact hdir.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · exact hk.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · intro a
    apply le_trans _ (Nat.le_add_left _ _)
    apply (NormalForm.transform_size (FixedProjection.direction A i) a 0).trans
    simp only [NormalForm.transformBound, entryPoly, eval_mul, eval_add, eval_C]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hdir _) _)

end FlatnessBits.OriginWords
