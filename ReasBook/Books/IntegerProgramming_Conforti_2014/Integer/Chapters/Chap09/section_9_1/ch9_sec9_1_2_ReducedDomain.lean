/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedProjection

/-! Use the normalized projections for boundedness, emptiness and fixed
rows. The same failed tests stop the procedure at the same branches. -/
namespace FlatnessBits.ReducedBounded
open ProjectionPolynomial Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def coord (j : Fin n) : Option (Bool × ℕ) := do
  let (z,t) ← ReducedProjection.project A b (Pi.single j 1)
  let (ok,u) ← TwoSigns.test z
  return (ok,t+u)

def coordCost (j : Fin n) := ReducedProjection.cost (WordProjection.graph A b (Pi.single j 1)) +
  TwoSigns.cost (BoundedTest.coord A b j)

theorem coord_spec (j : Fin n) :
    coord A b j = some (BoundedTest.twoSided (BoundedTest.coord A b j),coordCost A b j) := by
  simp [coord,ReducedProjection.project_spec,TwoSigns.execution,coordCost,BoundedTest.coord]

def check : Option (Bool × ℕ) := do
  let (flags,t) ← FractionValue.tabulate n (coord A b)
  return (decide (∀ i, flags i = true), t)

def cost := ∑ j, coordCost A b j

theorem execution : check A b = some (BoundedTest.check A b,cost A b) := by
  unfold check
  rw [FractionValue.tabulate_spec _ _ _ _ (coord_spec A b)]
  rfl

theorem covers : ReductionBudget.Covers (cost A b) (WordBounded.cost A b) :=
  ReductionBudget.total fun j ↦ ReductionBudget.plus
    (ReducedProjection.covers (WordProjection.graph A b (Pi.single j 1)))
    (ReducedSearch.replaceCost (TwoSigns.cost (BoundedTest.coord A b j)))

end FlatnessBits.ReducedBounded

namespace FlatnessBits.ReducedFixed
open FractionExpr ReductionBudget
open WordFixed (flag)
variable {n : ℕ} (v : Fin n → ℚ)

private def scan : List (Fin n) → Option (Bool × ℕ)
  | [] => some (false,0)
  | j :: js => do
    let (nz,t) ← DetSign.test (.lit (v j))
    let (any,u) ← scan js
    return (nz || any,t+u)

private def charges (js : List (Fin n)) :=
  (js.map (fun j ↦ DetSign.subtotal (.lit (v j)))).sum

private theorem scan_spec (js : List (Fin n)) :
    scan v js = some (js.any (fun j ↦ decide (v j ≠ 0)), charges v js) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [scan, DetSign.execution, val, ih, charges]

private theorem scan_all :
    scan v (List.finRange n) = some (decide (v ≠ 0), charges v (List.finRange n)) := by
  rw [scan_spec]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,funext_iff]

private def equalEnds : Option (ℚ × ℚ) → Option (Bool × ℕ)
  | none => some (false,0)
  | some (l,u) => do
    let (apart,t) ← DetSign.test (.sub (.lit l) (.lit u))
    return (!apart,t)

private def compareCost : Option (ℚ × ℚ) → ℕ
  | none => 0
  | some (l,u) => DetSign.subtotal (.sub (.lit l) (.lit u))

variable (s : Projection.System (n + 1))

def run : Option (Bool × ℕ) := do
  let (z,t) ← ReducedExtrema.read s
  let (nz,u) ← scan v (List.finRange n)
  let (same,w) ← equalEnds z
  return (nz && same,t+u+w)

def cost := ReducedExtrema.subtotal s + charges v (List.finRange n) +
  compareCost (Endpoints.bounds (Projection.first s).A (Projection.first s).b)

theorem execution : run v s =
    some (flag v (Endpoints.bounds (Projection.first s).A (Projection.first s).b),cost v s) := by
  rw [run, ReducedExtrema.read_spec, scan_all, cost]
  rcases Endpoints.bounds (Projection.first s).A (Projection.first s).b with _ | ⟨l,u⟩ <;>
    simp [equalEnds,DetSign.execution,compareCost,val,flag,sub_eq_zero]

theorem covers : Covers (cost v s) (WordFixed.cost v s) := by
  unfold cost WordFixed.cost
  cases Endpoints.bounds (Projection.first s).A (Projection.first s).b with
  | none =>
    exact plus (plus (ReducedExtrema.read_covers s) (ReducedSearch.replaceCost (charges v (List.finRange n))))
      (ReducedSearch.replaceCost 0)
  | some pair =>
    obtain ⟨l,u⟩ := pair
    exact plus (plus (ReducedExtrema.read_covers s) (ReducedSearch.replaceCost (charges v (List.finRange n))))
      (ReducedSearch.replaceCost (DetSign.subtotal (.sub (.lit l) (.lit u))))

end FlatnessBits.ReducedFixed

namespace FlatnessBits.ReducedRows
open WordRows (flag)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def scan : Option (Option (Fin m) × ℕ) := do
  let (flags,t) ← FractionValue.tabulate m (fun i ↦ ReducedFixed.run (A i) (RowGraph.graph A b i))
  return ((List.finRange m).find? flags,t)

def cost := ∑ i, ReducedFixed.cost (A i) (RowGraph.graph A b i)

theorem execution :
    scan A b = some ((List.finRange m).find? (flag A b),cost A b) := by
  have h := FractionValue.tabulate_spec m (fun i ↦ ReducedFixed.run (A i) (RowGraph.graph A b i))
    (flag A b) (fun i ↦ ReducedFixed.cost (A i) (RowGraph.graph A b i))
    (fun i ↦ ReducedFixed.execution _ _)
  unfold scan
  rw [h]
  rfl

theorem covers : ReductionBudget.Covers (cost A b) (WordRows.cost A b) :=
  ReductionBudget.total fun i ↦ ReducedFixed.covers (A i) (RowGraph.graph A b i)

variable (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ)

theorem scan_spec (hc : IsCompact (rational_matrix_polyhedron U v))
    (hne : (rational_matrix_polyhedron U v).Nonempty) :
    scan U v = some (BranchSearch.scan U v,cost U v) := by
  have hf := (WordRows.execution U v).symm.trans (WordRows.scan_spec U v hc hne)
  rw [execution,(Prod.mk.inj (Option.some.inj hf)).1]

end FlatnessBits.ReducedRows

namespace FlatnessBits.ReducedDomain
open Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def noFixed : Option (Bool × ℕ) := do
  if n = 0 then return (true,0)
  let (i,t) ← ReducedRows.scan A b
  return (i.isNone,t)

def rowCost := if n = 0 then 0 else ReducedRows.cost A b

theorem rows_spec (hc : IsCompact (rational_matrix_polyhedron A b))
    (hne : (rational_matrix_polyhedron A b).Nonempty) :
    noFixed A b = some (DomainTest.noFixed A b,rowCost A b) := by
  cases n with
  | zero => rfl
  | succ n => simp [noFixed,rowCost,ReducedRows.scan_spec A b hc hne,DomainTest.noFixed]

def check : Option (Bool × ℕ) := do
  let (bounded,t) ← ReducedBounded.check A b
  if !bounded then return (false,t)
  let (zero,u) ← ReducedExtrema.run A b 0
  if zero.isNone then return (false,t+u)
  let (ok,v) ← noFixed A b
  return (ok,t+u+v)

def cost :=
  let t := ReducedBounded.cost A b
  if BoundedTest.check A b then
    let u := ReducedExtrema.cost A b 0
    if (Projection.extrema A b 0).isNone then t+u else t+u+rowCost A b
  else t

theorem execution : check A b = some (DomainTest.check A b,cost A b) := by
  cases hb : BoundedTest.check A b with
  | false => simp [check,ReducedBounded.execution,hb,DomainTest.check,cost]
  | true =>
    have hc := BoundedTest.sound A b hb
    cases he : Projection.extrema A b 0 with
    | none => simp [check,ReducedBounded.execution,hb,ReducedExtrema.execution,he,DomainTest.check,cost]
    | some p =>
      have hne : (rational_matrix_polyhedron A b).Nonempty := by
        by_contra hem
        have he' := (Projection.extrema_none A b 0 hc).mpr (Set.not_nonempty_iff_eq_empty.mp hem)
        rw [he] at he'
        contradiction
      simp [check,ReducedBounded.execution,hb,ReducedExtrema.execution,he,rows_spec A b hc hne,
        DomainTest.check,cost]

open ReductionBudget

theorem covers : Covers (cost A b) (WordDomain.cost A b) := by
  have hr : Covers (rowCost A b) (WordDomain.rowCost A b) := by
    unfold rowCost WordDomain.rowCost
    split
    · exact ReducedSearch.replaceCost 0
    · exact ReducedRows.covers A b
  have ht := ReducedBounded.covers A b
  have hu := ReducedExtrema.covers A b 0
  simp only [cost,WordDomain.cost]
  split_ifs
  · exact plus ht hu
  · exact plus (plus ht hu) hr
  · exact ht

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    cost U v ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := WordDomain.polynomial d
  exact ⟨transform p,fun U v ↦ bounded (covers U v) (hp U v)⟩

def gate : Bool × ℕ := (check A b).get (by rw [execution]; rfl)

theorem gate_spec : gate A b = (DomainTest.check A b,cost A b) :=
  Option.get_of_eq_some _ (execution A b)

end FlatnessBits.ReducedDomain
