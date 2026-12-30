/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReductionSum
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordExtrema

/-! The execution paths of ProjectionTable, WordProjection and WordEndpoints
with normalization of every rational table entry and endpoint quotient.
Sign and ordering tests already act directly on the words. -/

namespace FlatnessBits
open ReductionBudget

namespace ReducedTable
open FractionExpr ProjectionEntry FractionValue

variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
variable (rs : List (Projection.Index m))

def col (v : Fin m → ℚ) :=
  tabulate rs.length (fun i ↦ ReducedValue.eval (entry A v (rs.get i)))

def colCost (v : Fin m → ℚ) :=
  ∑ i : Fin rs.length, let e := entry A v (rs.get i); ReducedValue.cost e

theorem col_spec (v : Fin m → ℚ) :
    col A rs v = some ((fun i ↦ Projection.combine A v (rs.get i)),colCost A rs v) := by
  unfold col colCost
  apply tabulate_spec
  intro i
  rw [ReducedValue.execution, correct]

def run : Option (Projection.System n × ℕ) := do
  let (vs,t) ← tabulate n (fun j ↦ col A rs (fun r ↦ A r j.castSucc))
  let (u,t') ← col A rs b
  return (⟨rs.length, Matrix.of fun i j ↦ vs j i, u⟩,t+t')

def cost := (∑ j : Fin n, colCost A rs (fun r ↦ A r j.castSucc)) + colCost A rs b

theorem execution : run A b (Projection.rows A) =
    some (Projection.step A b,cost A b (Projection.rows A)) := by
  have h := tabulate_spec n (fun j ↦ col A (Projection.rows A) (fun r ↦ A r j.castSucc))
    (fun j i ↦ Projection.combine A (fun r ↦ A r j.castSucc) ((Projection.rows A).get i))
    (fun j ↦ colCost A (Projection.rows A) (fun r ↦ A r j.castSucc))
    (fun _ ↦ col_spec _ _ _)
  unfold run
  rw [h]
  simp only [Option.bind_eq_bind,Option.bind_some,col_spec]
  rfl

theorem col_covers (v : Fin m → ℚ) :
    Covers (colCost A rs v) (ProjectionTable.colCost A rs v) := by
  unfold colCost ProjectionTable.colCost
  exact total fun i ↦ scalar _

theorem covers : Covers (cost A b rs) (ProjectionTable.cost A b rs) := by
  unfold cost ProjectionTable.cost
  exact plus (total fun j ↦ col_covers A rs _) (col_covers A rs b)

end ReducedTable

namespace ReducedProjection
variable {n m : ℕ}

def step (s : Projection.System (n + 1)) : Option (Projection.System n × ℕ) := do
  let (rs,t) ← ProjectionSigns.rows s.A
  let (z,u) ← ReducedTable.run s.A s.b rs
  return (z,t+u)

def stepCost (s : Projection.System (n + 1)) :=
  ProjectionSigns.cost s.A + ReducedTable.cost s.A s.b (Projection.rows s.A)

theorem step_spec (s : Projection.System (n + 1)) :
    step s = some (Projection.step s.A s.b,stepCost s) := by
  simp [step,ProjectionSigns.execution,ReducedTable.execution,stepCost]

def first : {n : ℕ} → Projection.System (n + 1) → Option (Projection.System 1 × ℕ)
  | 0,s => some (s,0)
  | _+1,s => do
    let (z,t) ← step s
    let (v,u) ← first z
    return (v,t+u)

def cost : {n : ℕ} → Projection.System (n + 1) → ℕ
  | 0,_ => 0
  | _+1,s => stepCost s + cost (Projection.step s.A s.b)

theorem execution (s : Projection.System (n + 1)) :
    first s = some (Projection.first s,cost s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [first,step_spec,ih,Projection.first,cost]

theorem covers (s : Projection.System (n + 1)) :
    Covers (cost s) (WordProjection.cost s) := by
  induction n with
  | zero => exact ReducedSearch.replaceCost 0
  | succ n ih =>
    rw [cost,WordProjection.cost,stepCost,WordProjection.stepCost]
    exact plus (plus (ReducedSearch.replaceCost _) (ReducedTable.covers _ _ _)) (ih _)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def project := first (WordProjection.graph A b d)

theorem project_spec :
    project A b d = some (Projection.project A b d,cost (WordProjection.graph A b d)) :=
  execution _

end ReducedProjection

namespace ReducedEndpoints
open FractionExpr
variable (s : Projection.System 1)

private def quotients : List (Fin s.m) → Option (List ℚ × ℕ)
  | [] => some ([],0)
  | i :: is => do
    let (q,t) ← ReducedQuotient.run (s.b i) (s.A i 0)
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
  (ids.map fun i ↦ ReducedQuotient.cost (s.b i) (s.A i 0)).sum
private def sideCost (upper : Bool) (ids : List (Fin s.m)) :=
  quotientCost s ids + WordExtreme.cost upper (ratios s ids)

def cost := ProjectionSigns.cost s.A + sideCost s false (neg s) + sideCost s true (pos s) +
  ((checks s (Interval.lo s.A s.b)).map FractionEval.steps).sum

private theorem quotients_spec (ids : List (Fin s.m)) :
    quotients s ids = some (ratios s ids, quotientCost s ids) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    simp [quotients,ReducedQuotient.execution,ih,ratios,quotientCost]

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

private def oldSide (upper : Bool) (ids : List (Fin s.m)) :=
  (ids.map fun i ↦ WordQuotient.cost (s.b i) (s.A i 0)).sum +
    WordExtreme.cost upper (ratios s ids)

private theorem side_covers (upper : Bool) (ids : List (Fin s.m)) :
    Covers (sideCost s upper ids) (oldSide s upper ids) := by
  unfold sideCost quotientCost oldSide
  apply plus _ (ReducedSearch.replaceCost _)
  exact ReductionBudget.list ids fun i ↦ quotient _ _

theorem covers : Covers (cost s) (WordEndpoints.cost s) := by
  change Covers (cost s) (ProjectionSigns.cost s.A + oldSide s false (neg s) +
    oldSide s true (pos s) + ((checks s (Interval.lo s.A s.b)).map FractionEval.steps).sum)
  unfold cost
  exact plus (plus (plus (ReducedSearch.replaceCost _) (side_covers s false _))
    (side_covers s true _)) (ReducedSearch.replaceCost _)

end ReducedEndpoints

namespace ReducedExtrema
open ProjectionPolynomial
variable {m n : ℕ}

def read (s : Projection.System (n + 1)) : Option (Option (ℚ × ℚ) × ℕ) := do
  let (z,t) ← ReducedProjection.first s
  let (answer,u) ← ReducedEndpoints.run z
  return (answer,t+u)

def subtotal (s : Projection.System (n + 1)) :=
  ReducedProjection.cost s + ReducedEndpoints.cost (Projection.first s)

theorem read_spec (s : Projection.System (n + 1)) :
    read s = some (Endpoints.bounds (Projection.first s).A (Projection.first s).b,subtotal s) := by
  simp [read,ReducedProjection.execution,ReducedEndpoints.execution,subtotal]

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def run := read (WordProjection.graph A b d)
def cost := subtotal (WordProjection.graph A b d)

theorem execution : run A b d = some (Projection.extrema A b d,cost A b d) :=
  read_spec _

theorem read_covers (s : Projection.System (n + 1)) :
    Covers (subtotal s) (WordExtrema.subtotal s) :=
  plus (ReducedProjection.covers s) (ReducedEndpoints.covers _)

theorem covers : Covers (cost A b d) (WordExtrema.cost A b d) :=
  read_covers _

theorem bound : cost A b d ≤ (ReductionBudget.transform (poly n)).eval (size A b d) :=
  ReductionBudget.bounded (covers A b d) (WordExtrema.bound A b d)

end ReducedExtrema
end FlatnessBits
