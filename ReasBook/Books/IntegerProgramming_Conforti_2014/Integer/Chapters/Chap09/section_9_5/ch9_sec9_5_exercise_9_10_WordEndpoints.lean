/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Endpoints
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSigns
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordQuotient
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordExtreme

/-! Endpoint extraction with word arithmetic. Costs are instruction subtotals
returned by sign, quotient, extreme-value and residual subprograms.
Host list and control operations are excluded. -/

namespace FlatnessBits.WordEndpoints
open FractionExpr
variable (s : Projection.System 1)

private def quotients : List (Fin s.m) → Option (List ℚ × ℕ)
  | [] => some ([],0)
  | i :: is => do
    let (q,t) ← WordQuotient.run (s.b i) (s.A i 0)
    let (qs,u) ← quotients is
    return (q::qs,t+u)

private def side (upper : Bool) (ids : List (Fin s.m)) : Option (ℚ × ℕ) := do
  let (qs,t) ← quotients s ids
  let (q,u) ← WordExtreme.run upper qs
  return (q,t+u)

private def checks (l : ℚ) := List.ofFn fun i ↦
  Expr.sub (.lit (s.b i)) (.mul (.lit l) (.lit (s.A i 0)))

def run : Option (Option (ℚ × ℚ) × ℕ) := do
  let (ps,ns,_,t) ← ProjectionSigns.scan s.A (List.finRange s.m)
  let (l,u) ← side s false ns
  let (r,v) ← side s true ps
  let (ok,w) ← FractionCost.run (checks s l)
  return ((if ok then some (l,r) else none), t+u+v+w)

private def neg := (List.finRange s.m).filter fun i ↦ decide (s.A i 0 < 0)
private def pos := (List.finRange s.m).filter fun i ↦ decide (0 < s.A i 0)
private def ratios (ids : List (Fin s.m)) := ids.map fun i ↦ s.b i / s.A i 0
private def quotientCost (ids : List (Fin s.m)) :=
  (ids.map fun i ↦ WordQuotient.cost (s.b i) (s.A i 0)).sum
private def sideCost (upper : Bool) (ids : List (Fin s.m)) :=
  quotientCost s ids + WordExtreme.cost upper (ratios s ids)

def cost := ProjectionSigns.cost s.A + sideCost s false (neg s) + sideCost s true (pos s) +
  ((checks s (Interval.lo s.A s.b)).map FractionEval.steps).sum

private theorem quotients_spec (ids : List (Fin s.m)) :
    quotients s ids = some (ratios s ids, quotientCost s ids) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    simp [quotients,WordQuotient.execution,ih,ratios,quotientCost]

private theorem side_spec (upper : Bool) (ids : List (Fin s.m)) :
    side s upper ids = some
      ((if h : (ratios s ids).toFinset.Nonempty then
          if upper then (ratios s ids).toFinset.min' h else (ratios s ids).toFinset.max' h
        else 0), sideCost s upper ids) := by
  simp [side,quotients_spec,WordExtreme.execution,sideCost]

private theorem neg_ratios : (ratios s (neg s)).toFinset = Interval.lowers s.A s.b := by
  ext
  simp [ratios,neg,Interval.lowers]

private theorem pos_ratios : (ratios s (pos s)).toFinset = Interval.uppers s.A s.b := by
  ext
  simp [ratios,pos,Interval.uppers]

private theorem checks_spec (l : ℚ) :
    FractionCost.run (checks s l) =
      some (decide (∀ i, l * s.A i 0 ≤ s.b i), ((checks s l).map FractionEval.steps).sum) := by
  rw [FractionCost.execution]
  apply congrArg some
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp [checks,List.all_eq_true,val]
  · rfl

theorem execution : run s = some (Endpoints.bounds s.A s.b, cost s) := by
  have hn : side s false (neg s) = some (Interval.lo s.A s.b, sideCost s false (neg s)) := by
    rw [side_spec,neg_ratios]
    rfl
  have hp : side s true (pos s) = some (Interval.hi s.A s.b, sideCost s true (pos s)) := by
    rw [side_spec,pos_ratios]
    rfl
  have hscan : ProjectionSigns.scan s.A (List.finRange s.m) =
      some (pos s, neg s, (List.finRange s.m).filter (fun i ↦ decide (s.A i 0 = 0)),
        ProjectionSigns.cost s.A) := ProjectionSigns.scan_spec s.A _
  simp [run,hscan,hn,hp,checks_spec,cost,Endpoints.bounds]

private theorem ratio_size (k : ℕ) (h : Projection.Fits s k) (ids : List (Fin s.m)) :
    ∀ q ∈ ratios s ids, EncodingSize.rational q ≤ 4*k+3 := by
  intro q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  exact WordQuotient.size _ _ k (h.2 i) (h.1 i 0)

theorem lower_size (k : ℕ) (h : Projection.Fits s k) :
    EncodingSize.rational (Interval.lo s.A s.b) ≤ 4*k+3 := by
  rw [Interval.lo]
  split
  next hn =>
    apply ratio_size s k h (neg s)
    rw [← List.mem_toFinset, neg_ratios]
    exact Finset.max'_mem _ hn
  next =>
    rw [show EncodingSize.rational 0 = 2 by decide]
    omega

private theorem quotient_bound (k : ℕ) (h : Projection.Fits s k) (ids : List (Fin s.m)) :
    quotientCost s ids ≤ ids.length * (2 * FractionCost.limit (2*k+6)) := by
  induction ids with
  | nil => simp [quotientCost]
  | cons i is ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
    exact Nat.add_le_add (WordQuotient.bound _ _ k (h.2 i) (h.1 i 0)) ih

private theorem side_bound (k : ℕ) (h : Projection.Fits s k) (upper : Bool)
    (ids : List (Fin s.m)) (hl : ids.length ≤ s.m) :
    sideCost s upper ids ≤ s.m * (3 * FractionCost.limit (10*k+20)) := by
  have he := WordExtreme.bound upper (ratios s ids) (4*k+3) (ratio_size s k h ids)
  rw [ratios, List.length_map] at he
  apply (Nat.add_le_add (quotient_bound s k h ids) he).trans
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul hl
  have := FractionCost.mono (show 2*k+6 ≤ 10*k+20 by omega)
  have := FractionCost.mono (show 2*(4*k+3)+6 ≤ 10*k+20 by omega)
  omega

theorem bound (k : ℕ) (h : Projection.Fits s k) :
    cost s ≤ s.m * (10 * FractionCost.limit (10*k+20)) := by
  have ht := (ProjectionSigns.tight_bound s.A k fun i ↦ h.1 i _).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
      (FractionCost.mono (show k+6 ≤ 10*k+20 by omega))))
  have hn := side_bound s k h false (neg s) (by
    unfold neg
    exact List.length_filter_le _ _ |>.trans List.length_finRange.le)
  have hp := side_bound s k h true (pos s) (by
    unfold pos
    exact List.length_filter_le _ _ |>.trans List.length_finRange.le)
  have hw := FractionCost.sum_bound (checks s (Interval.lo s.A s.b)) (10*k+20) (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    have := lower_size s k h
    have := h.1 i 0
    have := h.2 i
    simp only [weight]
    omega)
  rw [show (checks s (Interval.lo s.A s.b)).length = s.m by simp [checks]] at hw
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht hn) hp) hw).trans
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

end FlatnessBits.WordEndpoints
