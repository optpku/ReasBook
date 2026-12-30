/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Data.List.MinMax
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_19
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Theorem 8.20 asks for the fast algorithm. The complexity target below
   remains open. The exhaustive search in this file proves optimality and
   counts width and demand tests, without claiming a bit-time bound. -/

section Theorem820

variable {m : ℕ}

/-- A cutting-stock input consists of the item widths `w`, the stock width `W`, and the demands
`b`, together with the standard well-formedness assumptions used in Theorem 8.19. -/
structure CuttingStockProblem (m : ℕ) where
  width : Fin m → ℕ
  stockWidth : ℕ
  demand : Fin m → ℕ
  width_pos : ∀ i, 0 < width i
  width_le_stockWidth : ∀ i, width i ≤ stockWidth

namespace CuttingStockProblem

/-- The largest entry in the natural cutting-stock formulation attached to `problem`. -/
def largestEntry (problem : CuttingStockProblem m) : ℕ :=
  max problem.stockWidth <|
    max (Finset.univ.sup fun i ↦ problem.width i) (Finset.univ.sup fun i ↦ problem.demand i)

/-- The type of optimal cutting-stock usage vectors for `problem`. -/
abbrev OptimalUsage (problem : CuttingStockProblem m) :=
  {x : cutting_stock_usage problem.width problem.stockWidth // x.IsOptimal problem.demand}

end CuttingStockProblem

/-- The discrete logarithmic factor in the running-time bound, modeled on the largest input entry.
-/
def cutting_stock_log_factor (a : ℕ) : ℕ :=
  Nat.log2 (a + 1) + 1

/-- Legacy fixed-dimension target. The printed theorem on p. 343
displays the product log a · 2^{O(m)}. Here C and c are quantified
after m, so this interface need not be uniform in m. See BitRun for
costs of the bit-list execution of the exhaustive benchmark. -/
def HasLogEntryExponentialRunningTime
    (runningTime : CuttingStockProblem m → ℕ) : Prop :=
  ∃ C c : ℕ, ∀ problem : CuttingStockProblem m,
    runningTime problem ≤
      cutting_stock_log_factor problem.largestEntry * (C * 2 ^ (c * m))

/-- Legacy interface, retained for compatibility only. Its time field is
independent of the solver, so inhabiting it would not establish Theorem 8.20. -/
structure CuttingStockAlgorithm (m : ℕ) where
  solve : (problem : CuttingStockProblem m) → problem.OptimalUsage
  runningTime : CuttingStockProblem m → ℕ
  runningTime_bound :
    HasLogEntryExponentialRunningTime runningTime

/-- A cutting-stock algorithm coerces to its solver map. -/
instance cuttingStockAlgorithmCoeFun (m : ℕ) :
    CoeFun (CuttingStockAlgorithm m)
      (fun _ ↦
        (problem : CuttingStockProblem m) → problem.OptimalUsage) where
  coe algorithm := algorithm.solve

namespace CuttingStockAlgorithm

/-- The optimal usage vector returned by `algorithm` on `problem`. -/
abbrev output
    {m : ℕ}
    (algorithm : CuttingStockAlgorithm m)
    (problem : CuttingStockProblem m) :
    cutting_stock_usage problem.width problem.stockWidth :=
  (algorithm problem).1

/-- The output of a cutting-stock algorithm is optimal for the input demand vector. -/
theorem output_spec
    {m : ℕ}
    (algorithm : CuttingStockAlgorithm m)
    (problem : CuttingStockProblem m) :
    (algorithm.output problem).IsOptimal problem.demand :=
  (algorithm problem).2

/-- A cutting-stock algorithm satisfies its explicit `log a · 2^{O(m)}` running-time bound. -/
theorem runningTime_le
    {m : ℕ}
    (algorithm : CuttingStockAlgorithm m) :
    ∃ C c : ℕ, ∀ problem : CuttingStockProblem m,
      algorithm.runningTime problem ≤
        cutting_stock_log_factor problem.largestEntry * (C * 2 ^ (c * m)) :=
  algorithm.runningTime_bound

end CuttingStockAlgorithm

/- An executable exhaustive benchmark.  The output is a list of rolls, so the
   evaluator never has to execute noncomputable Finsupp operations.  Only the
   proof interprets this list as a Gilmore–Gomory vector. -/
namespace CuttingStockProblem

def box (W : ℕ) : (k : ℕ) → List (Fin k → ℕ)
  | 0 => [fun _ => 0]
  | k+1 => (List.range (W+1)).flatMap fun a =>
      (box W k).map fun t => Fin.cons a t

lemma mem_box {W k : ℕ} (s : Fin k → ℕ) (h : ∀ i, s i ≤ W) : s ∈ box W k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ k ih =>
    rw [box, List.mem_flatMap]
    exact ⟨s 0, List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),
      List.mem_map.mpr ⟨Fin.tail s, ih _ (fun i => h i.succ), Fin.cons_self_tail s⟩⟩

variable (p : CuttingStockProblem m)
abbrev Roll := ↥(cutting_patterns p.stockWidth p.width)
abbrev Plan := List p.Roll

def fits (s : Fin m → ℕ) : Bool :=
  decide ((List.ofFn (fun i => p.width i * s i)).sum ≤ p.stockWidth)

lemma fits_iff (s : Fin m → ℕ) : p.fits s = true ↔ s ∈ cutting_patterns p.stockWidth p.width := by
  simp [fits, List.sum_ofFn]

/-- Filter one vector at a time, charging precisely one width test per vector. -/
def checkWidths : List (Fin m → ℕ) → List (Fin m → ℕ) × ℕ
  | [] => ([], 0)
  | s :: ss =>
    let tail := checkWidths ss
    (if p.fits s then s :: tail.1 else tail.1, tail.2 + 1)

lemma checkWidths_spec (ss : List (Fin m → ℕ)) :
    p.checkWidths ss = (ss.filter p.fits, ss.length) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [checkWidths,ih,List.filter_cons]

lemma fits_of_mem_checked {ss : List (Fin m → ℕ)} {s : Fin m → ℕ}
    (h : s ∈ (p.checkWidths ss).1) : p.fits s = true := by
  rw [checkWidths_spec] at h
  exact (List.mem_filter.mp h).2

def catalogue : List p.Roll × ℕ :=
  let checked := p.checkWidths (box p.stockWidth m)
  (checked.1.attach.map (fun s =>
    ⟨s.val, (p.fits_iff _).mp (p.fits_of_mem_checked s.property)⟩), checked.2)

def rolls : List p.Roll := p.catalogue.1

lemma mem_rolls (s : p.Roll) : s ∈ p.rolls := by
  have hb : ∀ i, s.val i ≤ p.stockWidth := by
    intro i
    exact (Nat.le_mul_of_pos_left _ (p.width_pos i)).trans
      ((Finset.single_le_sum (f := fun j => p.width j * s.val j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans s.property)
  have hs : s.val ∈ (box p.stockWidth m).filter p.fits :=
    List.mem_filter.mpr ⟨mem_box _ hb, (p.fits_iff _).mpr s.property⟩
  exact List.mem_map.mpr ⟨⟨s.val,by rw [checkWidths_spec]; exact hs⟩, List.mem_attach _ _, rfl⟩

/-- All roll sequences of length at most k, including the empty sequence. -/
def plans {α : Type} (r : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k+1 => [] :: ((plans r k).flatMap fun t => r.map (· :: t))

lemma mem_plans (x : p.Plan) (k : ℕ) (h : x.length ≤ k) : x ∈ plans p.rolls k := by
  induction k generalizing x with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [plans,hx]
  | succ k ih =>
    rw [plans, List.mem_cons]
    cases x with
    | nil => exact Or.inl rfl
    | cons s t =>
      exact Or.inr (List.mem_flatMap.mpr ⟨t, ih _ (Nat.le_of_succ_le_succ h),
        List.mem_map.mpr ⟨s, p.mem_rolls s, rfl⟩⟩)

noncomputable def usage (t : p.Plan) : cutting_stock_usage p.width p.stockWidth :=
  (t.map (fun s => Finsupp.single s 1)).sum

lemma usage_surjective (x : cutting_stock_usage p.width p.stockWidth) :
    ∃ t : p.Plan, p.usage t = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨[], by simp [usage]⟩
  | add x y hx hy =>
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    exact ⟨s ++ t, by simp [usage]⟩
  | single s b =>
    induction b with
    | zero => exact ⟨[], by simp [usage]⟩
    | succ b ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨s :: t, by rw [Finsupp.single_add, ← ht]; simp [usage, add_comm]⟩

lemma usage_sum (t : p.Plan) (a : (Fin m → ℕ) → ℕ) :
    (p.usage t).patternCount.sum (fun s k => a s * k) = (t.map (fun s => a s.val)).sum := by
  rw [cutting_stock_usage.patternCount, Finsupp.sum_embDomain]
  induction t with
  | nil => simp [usage]
  | cons s t ih =>
    have he : p.usage (s :: t) = Finsupp.single s 1 + p.usage t := by simp [usage]
    rw [he, Finsupp.sum_add_index' (by simp) (by intros; simp [Nat.left_distrib]),
      Finsupp.sum_single_index (by simp), ih]
    simp

lemma usage_objective (t : p.Plan) : (p.usage t).objective = t.length := by
  have h := p.usage_sum t (fun _ => 1)
  rw [Finsupp.sum, cutting_stock_usage.support_patternCount] at h
  simpa [cutting_stock_usage.objective, gilmore_gomory_objective,
    cutting_stock_usage.toPatternCount, List.map_const', List.sum_replicate] using h

def covers (t : p.Plan) : Bool :=
  (List.finRange m).all fun i => decide (p.demand i ≤ (t.map (fun s => s.val i)).sum)

lemma covers_iff (t : p.Plan) : p.covers t = true ↔ (p.usage t).Feasible p.demand := by
  rw [cutting_stock_usage.feasible_iff]
  simp only [covers, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
  refine forall_congr' fun i => ?_
  rw [← patternCount_sum_eq_patterns_sum, p.usage_sum t (fun s => s i)]

/-- Start with one roll per item. This gives a finite search radius even when m = 0. -/
def seed : p.Plan :=
  (List.finRange m).flatMap fun i =>
    List.replicate (p.demand i)
      ⟨Pi.single i 1, singleItemPattern_mem p.width p.stockWidth p.width_le_stockWidth i⟩

lemma seed_covers : p.covers p.seed = true := by
  simp only [covers, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
  intro i
  have hf {α : Type} (l : List α) (f : α → List ℕ) :
      (l.flatMap f).sum = (l.map (fun j => (f j).sum)).sum := by
    induction l <;> simp_all
  rw [seed, List.map_flatMap, hf, ← List.ofFn_eq_map, List.sum_ofFn]
  simp [Pi.single_apply, List.sum_replicate]

/-- The second component counts coverage tests, one for every candidate visited. -/
def scan (best : p.Plan) : List p.Plan → p.Plan × ℕ
  | [] => (best,0)
  | t :: ts =>
    let next := if p.covers t && decide (t.length < best.length) then t else best
    let result := scan next ts
    (result.1, result.2 + 1)

lemma scan_spec (best : p.Plan) (ts : List p.Plan) (hb : p.covers best = true) :
    p.covers (p.scan best ts).1 = true ∧ (p.scan best ts).1.length ≤ best.length ∧
    (∀ t ∈ ts, p.covers t = true → (p.scan best ts).1.length ≤ t.length) ∧
    (p.scan best ts).2 = ts.length := by
  induction ts generalizing best with
  | nil => simp [scan,hb]
  | cons t ts ih =>
    simp only [scan, List.length_cons, List.mem_cons, Bool.and_eq_true, decide_eq_true_eq]
    split
    · next h =>
        obtain ⟨hc,hl,ha,hn⟩ := ih t h.1
        refine ⟨hc, hl.trans h.2.le, ?_, by rw [hn]⟩
        rintro u (rfl|hu) hcov
        · exact hl
        · exact ha u hu hcov
    · next h =>
        obtain ⟨hc,hl,ha,hn⟩ := ih best hb
        refine ⟨hc, hl, ?_, by rw [hn]⟩
        rintro u (rfl|hu) hcov
        · exact hl.trans (le_of_not_gt fun hlt => h ⟨hcov,hlt⟩)
        · exact ha u hu hcov

def search : p.Plan × ℕ :=
  let initial := p.seed
  p.scan initial (plans p.rolls initial.length)

theorem search_optimal : (p.usage p.search.1).IsOptimal p.demand := by
  obtain ⟨hc,hl,ha,_⟩ := p.scan_spec _ (plans p.rolls p.seed.length) p.seed_covers
  refine ⟨(p.covers_iff _).mp hc, ?_⟩
  intro y hy
  obtain ⟨t,rfl⟩ := p.usage_surjective y
  rw [usage_objective,usage_objective]
  by_cases h : t.length ≤ p.seed.length
  · exact ha t (p.mem_plans t _ h) ((p.covers_iff _).mpr hy)
  · exact hl.trans (le_of_not_ge h)

def testCount (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => testCount r k * r + 1

lemma plans_length {α : Type} (r : List α) (k : ℕ) :
    (plans r k).length = testCount r.length k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [plans, testCount, List.length_flatMap, List.map_const', List.sum_replicate, ih]

theorem search_checks : p.search.2 = testCount p.rolls.length p.seed.length :=
  (p.scan_spec _ _ p.seed_covers).2.2.2.trans (plans_length _ _)

theorem search_checks_pos : 0 < p.search.2 := by
  rw [search_checks]
  cases p.seed.length <;> simp [testCount]

/-- A certified interpretation of the computed roll list. -/
noncomputable def certifiedUsage : p.OptimalUsage := ⟨_,p.search_optimal⟩

theorem exists_optimalUsage : Nonempty p.OptimalUsage := ⟨p.certifiedUsage⟩

lemma box_length (W k : ℕ) : (box W k).length = (W+1)^k := by
  induction k with
  | zero => simp [box]
  | succ k ih =>
    simp [box,List.length_flatMap,List.map_const',List.sum_replicate,ih,pow_succ, mul_comm]

lemma seed_length : p.seed.length = ∑ i, p.demand i := by
  simp [seed,List.length_flatMap, ← List.ofFn_eq_map,List.sum_ofFn]

theorem width_checks :
    (p.checkWidths (box p.stockWidth m)).2 = (p.stockWidth+1)^m := by
  rw [checkWidths_spec]; exact box_length _ _

theorem demand_checks :
    p.search.2 = testCount p.rolls.length (∑ i, p.demand i) := by
  rw [search_checks,seed_length]

/-- The two counters are returned by the same execution that produces the plan.
They count whole feasibility tests and do not count arithmetic bit operations. -/
def run : p.Plan × ℕ × ℕ :=
  let checked := p.catalogue
  let initial := p.seed
  let result := p.scan initial (plans checked.1 initial.length)
  (result.1, checked.2, result.2)

theorem run_spec :
    (p.usage p.run.1).IsOptimal p.demand ∧
    p.run.2.1 = (p.stockWidth+1)^m ∧
    p.run.2.2 = testCount p.rolls.length (∑ i, p.demand i) ∧
    0 < p.run.2.2 :=
  ⟨p.search_optimal,p.width_checks,p.demand_checks,p.search_checks_pos⟩

private lemma linear_lt_pow (k : ℕ) :
    (2*k+5)*(k+1) < 2^(2*k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+4 = (2*k+4)+2 by omega, pow_add]
    nlinarith

/-- Even for one item type the width sweep exceeds the legacy target.
This applies only to implementations performing this entire sweep. -/
theorem width_sweep_not_fast (cost : CuttingStockProblem 1 → ℕ)
    (hcost : ∀ q, (q.stockWidth+1)^1 ≤ cost q) :
    ¬ HasLogEntryExponentialRunningTime cost := by
  rintro ⟨C,c,h⟩
  let k := C * 2 ^ c
  let n := 2*k+4
  have he : 1 < 2^n := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by unfold n; omega)
  let q : CuttingStockProblem 1 :=
    ⟨fun _ => 1,2^n-1,fun _ => 1,fun _ => Nat.one_pos,fun _ => by change 1 ≤ 2^n-1; omega⟩
  have hmax : q.largestEntry = 2^n-1 := by
    simp [largestEntry,q,Finset.univ_unique]
    omega
  have hlo := (hcost q).trans (h q)
  rw [pow_one, hmax, cutting_stock_log_factor, Nat.sub_add_cancel he.le,
    Nat.log2_eq_log_two, Nat.log_pow Nat.one_lt_two, mul_one] at hlo
  change 2^n ≤ (n+1)*k at hlo
  exact (not_lt_of_ge (hlo.trans (Nat.mul_le_mul_left (n+1) (Nat.le_succ k))))
    (linear_lt_pow k)

theorem run_checks_not_fast :
    ¬ HasLogEntryExponentialRunningTime (fun p : CuttingStockProblem 1 =>
      p.run.2.1 + p.run.2.2) :=
  width_sweep_not_fast _ fun q => q.run_spec.2.1.symm.le.trans (Nat.le_add_right _ _)

end CuttingStockProblem

end Theorem820

namespace CuttingStockProblem

variable {m : ℕ} (p : CuttingStockProblem m)

private def parity (s : p.Roll) : Fin m → Fin 2 :=
  fun i => ⟨s.val i % 2, Nat.mod_lt _ (by decide)⟩

private def squares (s : p.Roll) : ℕ := ∑ i, s.val i ^ 2

private lemma midpoint (s t : p.Roll) (h : p.parity s = p.parity t) (hne : s ≠ t) :
    ∃ u : p.Roll, (∀ i, s.val i + t.val i = 2 * u.val i) ∧
      2 * p.squares u < p.squares s + p.squares t := by
  let r := fun i => (s.val i + t.val i)/2
  have hr (i : Fin m) : s.val i + t.val i = 2*r i := by
    have hh : s.val i % 2 = t.val i % 2 := congrArg Fin.val (congrFun h i)
    unfold r
    omega
  have hw : r ∈ cutting_patterns p.stockWidth p.width := by
    rw [mem_cutting_patterns_iff]
    have he : 2 * ∑ i, p.width i * r i =
        (∑ i, p.width i * s.val i) + ∑ i, p.width i * t.val i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.mul_add, hr i]
      ring
    have hsum := Nat.add_le_add
      ((mem_cutting_patterns_iff _ _ _).mp s.property)
      ((mem_cutting_patterns_iff _ _ _).mp t.property)
    omega
  refine ⟨⟨r,hw⟩,hr,?_⟩
  unfold squares
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    change 2*r i ^ 2 ≤ s.val i ^ 2 + t.val i ^ 2
    have hsq := congrArg (fun x : ℕ => x^2) (hr i)
    dsimp only at hsq
    rcases le_total (s.val i) (t.val i) with hle|hle
    · nlinarith [Nat.mul_le_mul_left (s.val i) hle,Nat.mul_le_mul_left (t.val i) hle,
        sq_nonneg ((t.val i : ℤ) - s.val i)]
    · nlinarith [sq_nonneg ((s.val i : ℤ) - t.val i)]
  · obtain ⟨i,hi⟩ : ∃ i, s.val i ≠ t.val i := by
      by_contra! he
      exact hne (Subtype.ext (funext he))
    refine ⟨i,Finset.mem_univ _,?_⟩
    change 2*r i ^ 2 < s.val i ^ 2 + t.val i ^ 2
    have hs : (s.val i : ℤ) + t.val i = 2*(r i : ℤ) := by exact_mod_cast hr i
    have hn : (s.val i : ℤ) - t.val i ≠ 0 := by omega
    have hi' : 2*(r i : ℤ)^2 < (s.val i : ℤ)^2 + (t.val i : ℤ)^2 := by
      nlinarith [sq_pos_of_ne_zero hn, congrArg (fun z : ℤ => z^2) hs]
    exact_mod_cast hi'

/-- A second support estimate. Among exact optimal usages minimize the
sum of squared pattern coordinates, with multiplicities. Two distinct
patterns of equal parity could be replaced by two copies of their midpoint. -/
theorem parity_support :
    ∃ x : cutting_stock_usage p.width p.stockWidth,
      x.IsOptimal p.demand ∧ ExactDemand p.demand x ∧ x.support.card ≤ 2^m := by
  classical
  let g : p.Roll → ℕ → ℕ := fun s k => p.squares s * k
  let Q := fun k : ℕ => ∃ x : cutting_stock_usage p.width p.stockWidth,
    x.IsOptimal p.demand ∧ ExactDemand p.demand x ∧ x.sum g = k
  have hex : ∃ k, Q k := by
    obtain ⟨x,ho,he⟩ := existsExactOptimalUsage p.width p.stockWidth p.demand
      p.width_le_stockWidth
    exact ⟨_,x,ho,he,rfl⟩
  obtain ⟨x,ho,he,hmin⟩ := Nat.find_spec hex
  refine ⟨x,ho,he,?_⟩
  suffices hinj : Function.Injective (fun s : x.support => p.parity s.val) by
    simpa using Fintype.card_le_of_injective _ hinj
  intro a b hab
  by_contra hn
  have hne : a.val ≠ b.val := fun e => hn (Subtype.ext e)
  obtain ⟨u,hu,hlt⟩ := p.midpoint a.val b.val hab hne
  let d := supportMultiplicity {a.val,b.val} 1
  let e : cutting_stock_usage p.width p.stockWidth := Finsupp.single u 2
  have hd : d ≤ x := by
    apply supportMultiplicity_le
    intro s hs
    apply Nat.pos_of_ne_zero
    apply Finsupp.mem_support_iff.mp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact a.property
    · exact b.property
  let y := x - d + e
  have hy : ExactDemand p.demand y := by
    intro i
    rw [patternCount_sum_eq_patterns_sum,← supportWeightedSum_eq_patternsWeightedSum]
    refine (exchangeSum_eq_of_le x d e hd (fun s n => s.val i * n)
      (by simp) (by intros; simp [Nat.mul_add]) ?_).trans (supportCoordinateSum_eq_exactDemand he i)
    unfold d e
    rw [supportMultiplicity_coordinateSum,Finsupp.sum_single_index (by simp)]
    simpa [supportSubsetSum,hne,mul_comm] using hu i
  have hobj : y.objective = x.objective := by
    rw [objective_eq_supportSum,objective_eq_supportSum]
    apply exchangeSum_eq_of_le x d e hd _ (by simp) (by simp)
    unfold d e
    rw [supportMultiplicity_objectiveSum,Finsupp.sum_single_index (by simp)]
    simp [hne]
  have ho' : y.IsOptimal p.demand := ⟨hy.feasible,fun z hz => hobj.le.trans (ho.2 z hz)⟩
  have hstat : e.sum g < d.sum g := by
    unfold d e
    rw [supportMultiplicity_sum _ _ _ (by simp [g]) (by simp [g,Nat.mul_add]),
      Finsupp.sum_single_index (by simp [g])]
    simpa [g,hne,mul_comm] using hlt
  have hless : y.sum g < x.sum g := by
    calc
      y.sum g = (x-d).sum g + e.sum g :=
        Finsupp.sum_add_index' (by simp [g]) (by simp [g,Nat.mul_add])
      _ < (x-d).sum g + d.sum g := Nat.add_lt_add_left hstat _
      _ = (x-d+d).sum g :=
        (Finsupp.sum_add_index' (by simp [g]) (by simp [g,Nat.mul_add])).symm
      _ = x.sum g := by rw [tsub_add_cancel_of_le hd]
  exact (not_lt_of_ge (Nat.find_min' hex (show Q (y.sum g) from ⟨y,ho',hy,rfl⟩)))
    (hless.trans_eq hmin)

end CuttingStockProblem

/- Compact output for the cutting-stock problem. Tables below store a
multiplicity with each distinct pattern. Neither the bounded exhaustive
search over such tables nor their serialization expands a count into rolls. -/
namespace CuttingStockProblem

variable {m : ℕ} (p : CuttingStockProblem m)

abbrev Table := List (p.Roll × ℕ)

/-- The alphabet has to hold every entry from 0 through a. -/
def fieldBits := p.largestEntry.log2 + 1

def demandBox := (List.ofFn fun i => p.demand i + 1).prod

/-- Take the smaller of the integer 8.19 bound and the parity bound. -/
def rowLimit := min p.demandBox.log2 (2^m)

lemma rowLimit_parity : p.rowLimit ≤ 2^m := min_le_right _ _

lemma demandBox_eq : p.demandBox = ∏ i, (p.demand i + 1) := List.prod_ofFn

lemma demandBox_pos : 0 < p.demandBox := by
  rw [demandBox_eq]
  exact Finset.prod_pos fun i _ => Nat.succ_pos _

lemma rowLimit_power : 2^p.rowLimit ≤ p.demandBox :=
  (Nat.le_log2 p.demandBox_pos.ne').mp (min_le_left _ _)

lemma demand_le (i : Fin m) : p.demand i ≤ p.largestEntry :=
  (Finset.le_sup (f := p.demand) (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

lemma field_fits : p.largestEntry < 2 ^ p.fieldBits := Nat.lt_log2_self

lemma roll_le (s : p.Roll) (i : Fin m) : s.val i ≤ p.largestEntry := by
  have h : s.val i ≤ p.stockWidth :=
    (Nat.le_mul_of_pos_left _ (p.width_pos i)).trans
      ((Finset.single_le_sum (f := fun j => p.width j * s.val j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans s.property)
  exact h.trans (le_max_left _ _)

lemma rowLimit_le : p.rowLimit ≤ m * p.fieldBits := by
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  refine p.rowLimit_power.trans ?_
  rw [demandBox_eq, Nat.mul_comm, pow_mul]
  exact (Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun i _ => show p.demand i + 1 ≤ 2 ^ p.fieldBits from
      Nat.succ_le_of_lt ((p.demand_le i).trans_lt p.field_fits))).trans (by simp)

lemma rowLimit_log_bound :
    (p.rowLimit : ℝ) ≤ ∑ i, Real.logb 2 ((p.demand i : ℝ) + 1) := by
  have h : 2 ^ p.rowLimit ≤ ∏ i, (p.demand i + 1) := by
    rw [← demandBox_eq]; exact p.rowLimit_power
  have h' : (2 : ℝ) ^ p.rowLimit ≤ ∏ i, ((p.demand i : ℝ) + 1) := by exact_mod_cast h
  have hm := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) (by positivity) h'
  rw [Real.logb_pow, logb_prod_two (s := Finset.univ)
    (f := fun i => (p.demand i : ℝ) + 1) (fun _ _ => by positivity)] at hm
  simpa using hm

noncomputable def tableUsage (t : p.Table) : cutting_stock_usage p.width p.stockWidth :=
  (t.map (fun e => Finsupp.single e.1 e.2)).sum

def countRolls (t : p.Table) := (t.map Prod.snd).sum

def supplied (t : p.Table) (i : Fin m) := (t.map fun e => e.1.val i * e.2).sum

lemma table_sum (t : p.Table) (a : p.Roll → ℕ) :
    (p.tableUsage t).sum (fun s k => a s * k) =
      (t.map (fun e => a e.1 * e.2)).sum := by
  induction t with
  | nil => simp [tableUsage]
  | cons e t ih =>
    have he : p.tableUsage (e :: t) = Finsupp.single e.1 e.2 + p.tableUsage t :=
      by simp [tableUsage]
    rw [he, Finsupp.sum_add_index' (by simp) (by intros; simp [Nat.left_distrib]),
      Finsupp.sum_single_index (by simp), ih]
    simp

lemma table_objective (t : p.Table) : (p.tableUsage t).objective = p.countRolls t := by
  rw [objective_eq_supportSum]
  simpa [countRolls] using p.table_sum t (fun _ => 1)

lemma table_exact (t : p.Table) :
    ExactDemand p.demand (p.tableUsage t) ↔ ∀ i, p.supplied t i = p.demand i := by
  unfold ExactDemand
  apply forall_congr'
  intro i
  rw [cutting_stock_usage.patternCount,Finsupp.sum_embDomain]
  change ((p.tableUsage t).sum (fun s k => s.val i * k) = p.demand i) ↔ _
  rw [p.table_sum t (fun s => s.val i)]
  rfl

/-- Accept only canonical support rows, positive bounded counts, and exact demand. -/
def valid (t : p.Table) : Bool :=
  decide (t.map Prod.fst).Nodup &&
  t.all (fun e => decide (0 < e.2 ∧ e.2 ≤ p.largestEntry)) &&
  (List.finRange m).all (fun i => decide (p.supplied t i = p.demand i))

lemma valid_iff (t : p.Table) :
    p.valid t = true ↔ ((t.map Prod.fst).Nodup ∧
      ∀ e ∈ t, 0 < e.2 ∧ e.2 ≤ p.largestEntry) ∧ ExactDemand p.demand (p.tableUsage t) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const, table_exact]

/-- The injective subset-sum argument of 8.19 also excludes the all-zero
pattern. For a nonzero pattern the exact demand bounds its multiplicity. -/
theorem sparse_witness :
    ∃ t : p.Table, p.valid t = true ∧ t.length ≤ p.rowLimit ∧
      (p.tableUsage t).IsOptimal p.demand := by
  classical
  obtain ⟨x,ho,he,hs⟩ := existsExactOptimalUsageMinimizingSupport p.width p.stockWidth
    p.demand p.width_le_stockWidth
  have hi := supportSubsetSum_injective_of_minimalSupport ho he hs
  let F : {U // U ∈ x.support.powerset} → ∀ i, Fin (p.demand i + 1) :=
    fun U i => ⟨supportSubsetSum U.val i, Nat.lt_succ_of_le
      (supportSubsetSum_le_of_exactDemand he (Finset.mem_powerset.mp U.property) i)⟩
  have hinj : Function.Injective F := by
    intro U V h
    exact Subtype.ext (hi U.property V.property
      (funext fun i => congrArg Fin.val (congrFun h i)))
  have hc : x.support.card ≤ p.rowLimit := by
    apply le_min
    · apply (Nat.le_log2 p.demandBox_pos.ne').mpr
      rw [demandBox_eq]
      simpa using Fintype.card_le_of_injective F hinj
    · obtain ⟨y,hyo,hye,hy⟩ := p.parity_support
      exact (hs y hyo hye).trans hy
  have hmul (s : p.Roll) (h : s ∈ x.support) : x s ≤ p.largestEntry := by
    have hn : ∃ i, 0 < s.val i := by
      by_contra! hz
      have hne : ({s} : Finset p.Roll) = ∅ :=
        hi (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h))
          (Finset.mem_powerset.mpr (Finset.empty_subset _)) (by
            funext i
            simp [supportSubsetSum, Nat.eq_zero_of_le_zero (hz i)])
      simp at hne
    obtain ⟨i,hi⟩ := hn
    have hn := Finset.single_le_sum (f := fun u : p.Roll => u.val i * x u)
      (fun _ _ => Nat.zero_le _) h
    rw [supportCoordinateSum_eq_exactDemand he] at hn
    exact (Nat.le_mul_of_pos_left _ hi).trans (hn.trans (p.demand_le i))
  let t := x.support.toList.map (fun s => (s,x s))
  have ht : p.tableUsage t = x := by
    unfold tableUsage t
    rw [List.map_map, ← List.sum_toFinset _ x.support.nodup_toList, Finset.toList_toFinset]
    exact Finsupp.sum_single x
  refine ⟨t,(p.valid_iff t).mpr ⟨⟨?_,?_⟩,ht.symm ▸ he⟩,by simpa [t] using hc,ht.symm ▸ ho⟩
  · simpa [t,Function.comp_def] using x.support.nodup_toList
  · intro e h
    obtain ⟨s,hm,rfl⟩ := List.mem_map.mp h
    have hm' := Finset.mem_toList.mp hm
    exact ⟨Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm'),hmul s hm'⟩

end CuttingStockProblem

namespace CuttingStockProblem

variable {m : ℕ} (p : CuttingStockProblem m)

/-- Exhaustive comparison in the compact representation. As in the roll
benchmark, the list of candidates can be very large. -/
def rowsFrom (r : List p.Roll) : List (p.Roll × ℕ) :=
  r.flatMap fun s => (List.range p.largestEntry).map fun k => (s,k+1)

def tableRows := p.rowsFrom p.rolls

/-- One validity decision per candidate. Some decisions can stop early,
so the count is not a count of arithmetic operations. -/
def checkTables : List p.Table → List p.Table × ℕ
  | [] => ([],0)
  | t::ts =>
    let tail := checkTables ts
    (if p.valid t then t :: tail.1 else tail.1, tail.2+1)

lemma checkTables_eq (ts : List p.Table) :
    p.checkTables ts = (ts.filter p.valid,ts.length) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [checkTables,ih,List.filter_cons]

def validTables : List p.Table :=
  (p.checkTables (plans p.tableRows p.rowLimit)).1

def tableSearch : p.Table :=
  (p.validTables.argmin p.countRolls).getD []

private lemma mem_plans_iff {α : Type} (r : List α) (t : List α) (k : ℕ) :
    t ∈ plans r k ↔ t.length ≤ k ∧ ∀ e ∈ t, e ∈ r := by
  induction k generalizing t with
  | zero => cases t <;> simp [plans]
  | succ k ih =>
    cases t with
    | nil => simp [plans]
    | cons e t =>
      simp [plans,ih]
      tauto

lemma validTables_iff (t : p.Table) :
    t ∈ p.validTables ↔ p.valid t = true ∧ t.length ≤ p.rowLimit := by
  rw [validTables,checkTables_eq,List.mem_filter,mem_plans_iff]
  constructor
  · exact fun h => ⟨h.2,h.1.1⟩
  rintro ⟨hv,hl⟩
  refine ⟨⟨hl,?_⟩,hv⟩
  rintro ⟨s,k⟩ hk
  obtain ⟨hp,ha⟩ := ((p.valid_iff _).mp hv).1.2 _ hk
  change 0 < k at hp
  change k ≤ p.largestEntry at ha
  exact List.mem_flatMap.mpr ⟨s,p.mem_rolls s,List.mem_map.mpr
    ⟨k-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel hp]⟩⟩

theorem tableSearch_spec :
    (p.tableUsage p.tableSearch).IsOptimal p.demand ∧
    ExactDemand p.demand (p.tableUsage p.tableSearch) ∧
    p.tableSearch.length ≤ p.rowLimit ∧
    (p.tableSearch.map Prod.fst).Nodup ∧
    ∀ e ∈ p.tableSearch, 0 < e.2 ∧ e.2 ≤ p.largestEntry := by
  obtain ⟨t,hv,hl,ho⟩ := p.sparse_witness
  have hm := (p.validTables_iff _).mpr ⟨hv,hl⟩
  have hg : p.tableSearch ∈ p.validTables.argmin p.countRolls := by
    unfold tableSearch
    cases h : p.validTables.argmin p.countRolls with
    | none => rw [List.argmin_eq_none.mp h] at hm; simp at hm
    | some s => rfl
  obtain ⟨hv',hl'⟩ := (p.validTables_iff _).mp (List.argmin_mem hg)
  obtain ⟨⟨hd,hc⟩,he⟩ := (p.valid_iff _).mp hv'
  refine ⟨⟨he.feasible,?_⟩, he,hl',hd,hc⟩
  intro y hy
  apply le_trans _ (ho.2 y hy)
  rw [table_objective,table_objective]
  exact List.le_of_mem_argmin hm hg

end CuttingStockProblem

namespace CuttingStockProblem.Binary

/-- A stream built from the end. The second component counts actual emitted
bits. It does not stand for running time of the underlying natural arithmetic. -/
abbrev Stream := List Bool × ℕ

def putBit (b : Bool) (out : Stream) : Stream := (b :: out.1, out.2 + 1)

def putWord : ℕ → ℕ → Stream → Stream
  | 0, _, out => out
  | k+1, x, out => putBit (decide (x % 2 = 1)) (putWord k (x / 2) out)

def readWord : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, bits => some (0,bits)
  | _+1, [] => none
  | k+1, b :: rest => do
    let (x,tail) ← readWord k rest
    return (b.toNat + 2*x,tail)

lemma read_put_word (k x : ℕ) (out : Stream) (hx : x < 2^k) :
    readWord k (putWord k x out).1 = some (x,out.1) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this,readWord,putWord]
  | succ k ih =>
    rw [pow_succ] at hx
    have hd : x/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
    have hb : (decide (x % 2 = 1)).toNat = x%2 := by
      by_cases h : x%2=1
      · simp [h]
      · simp [show x%2 = 0 by omega]
    simp [putWord,putBit,readWord,ih _ hd,hb,Nat.mod_add_div]

def putFields (w : ℕ) : (k : ℕ) → (Fin k → ℕ) → Stream → Stream
  | 0, _, out => out
  | k+1, f, out => putWord w (f 0) (putFields w k (Fin.tail f) out)

def readFields (w : ℕ) : (k : ℕ) → List Bool → Option ((Fin k → ℕ) × List Bool)
  | 0, bits => some (Fin.elim0,bits)
  | k+1, bits => do
    let (x,rest) ← readWord w bits
    let (v,tail) ← readFields w k rest
    return (Fin.cons x v,tail)

lemma read_put_fields (w k : ℕ) (f : Fin k → ℕ) (out : Stream) (hf : ∀ i, f i < 2^w) :
    readFields w k (putFields w k f out).1 = some (f,out.1) := by
  induction k with
  | zero =>
    rw [putFields, readFields]
    exact congrArg (fun g => some (g,out.1)) (Subsingleton.elim _ _)
  | succ k ih =>
    simp [putFields,readFields,read_put_word w _ _ (hf 0),
      ih (Fin.tail f) (fun i => hf i.succ),Fin.cons_self_tail]

lemma readWord_spec {w x : ℕ} {bits tail : List Bool} (h : readWord w bits = some (x,tail)) :
    x < 2^w ∧ bits.length = w + tail.length := by
  induction w generalizing x bits tail with
  | zero => simp [readWord] at h; obtain ⟨rfl,rfl⟩ := h; simp
  | succ w ih =>
    cases bits with
    | nil => simp [readWord] at h
    | cons b bs =>
      cases hr : readWord w bs with
      | none => simp [readWord,hr] at h
      | some r =>
        obtain ⟨y,t⟩ := r
        obtain ⟨hx,hl⟩ := ih hr
        simp [readWord,hr] at h
        rw [pow_succ,List.length_cons]
        obtain ⟨rfl,rfl⟩ := h
        cases b <;> simp <;> omega

lemma readFields_spec {w k : ℕ} {f : Fin k → ℕ} {bits tail : List Bool}
    (h : readFields w k bits = some (f,tail)) :
    (∀ i, f i < 2^w) ∧ bits.length = k*w + tail.length := by
  induction k generalizing bits tail with
  | zero =>
    simp [readFields] at h
    exact ⟨fun i => Fin.elim0 i,by simp [h]⟩
  | succ k ih =>
    cases hr : readWord w bits with
    | none => simp [readFields,hr] at h
    | some r =>
      obtain ⟨x,bs⟩ := r
      obtain ⟨hx,hl⟩ := readWord_spec hr
      cases ht : readFields w k bs with
      | none => simp [readFields,hr,ht] at h
      | some r =>
        obtain ⟨y,t⟩ := r
        obtain ⟨hy,hn⟩ := ih ht
        simp [readFields,hr,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨fun i => ?_,by rw [Nat.succ_mul]; omega⟩
        exact Fin.cases (by simpa using hx) (fun j => by simpa using hy j) i

variable (measure : Stream → ℕ)
    (hbit : ∀ b out, measure (putBit b out) = measure out + 1)

include hbit in
lemma word_measure (k x : ℕ) (out : Stream) :
    measure (putWord k x out) = measure out + k := by
  induction k generalizing x with
  | zero => simp [putWord]
  | succ k ih => rw [putWord,hbit,ih]; omega

include hbit in
lemma fields_measure (w k : ℕ) (f : Fin k → ℕ) (out : Stream) :
    measure (putFields w k f out) = measure out + k*w := by
  induction k with
  | zero => simp [putFields]
  | succ k ih =>
    rw [putFields,word_measure measure hbit,ih,Nat.succ_mul]; omega

end CuttingStockProblem.Binary

namespace CuttingStockProblem

open Binary
variable {m : ℕ} (p : CuttingStockProblem m)

def rowFields (e : p.Roll × ℕ) : Fin (m+1) → ℕ := Fin.cons e.2 e.1.val

def putRows : p.Table → Stream → Stream
  | [], out => out
  | e :: t, out => putFields p.fieldBits (m+1) (p.rowFields e) (putRows t out)

/-- The original input determines both field width and allowed row count.
There is no uncharged header giving the support size. End of stream ends
the table. Truncation, excess rows and oversize patterns yield none. -/
def readRows : ℕ → List Bool → Option p.Table
  | _, [] => some []
  | 0, _ :: _ => none
  | k+1, b :: bits => do
    let (f,tail) ← readFields p.fieldBits (m+1) (b :: bits)
    if h : p.fits (Fin.tail f) then
      let t ← readRows k tail
      return (⟨Fin.tail f,(p.fits_iff _).mp h⟩, f 0) :: t
    else none

def encode (t : p.Table) := p.putRows t ([],0)
def decode (bits : List Bool) := p.readRows p.rowLimit bits

lemma rows_measure (measure : Stream → ℕ)
    (hbit : ∀ b out, measure (putBit b out) = measure out + 1) (t : p.Table) (out : Stream) :
    measure (p.putRows t out) = measure out + t.length*((m+1)*p.fieldBits) := by
  induction t with
  | nil => simp [putRows]
  | cons e t ih =>
    rw [putRows,fields_measure measure hbit,ih,List.length_cons]; ring

lemma encode_size (t : p.Table) :
    (p.encode t).1.length = t.length * ((m+1)*p.fieldBits) ∧
    (p.encode t).2 = (p.encode t).1.length := by
  have h := p.rows_measure (fun out => out.1.length) (fun _ _ => rfl) t ([],0)
  have h' := p.rows_measure Prod.snd (fun _ _ => rfl) t ([],0)
  simp only [List.length_nil, Nat.zero_add] at h h'
  exact ⟨h,h'.trans h.symm⟩

lemma read_rows_cons (k : ℕ) (bits : List Bool) (h : bits ≠ []) :
    p.readRows (k+1) bits =
      (do
        let (f,tail) ← readFields p.fieldBits (m+1) bits
        if h : p.fits (Fin.tail f) then
          let t ← p.readRows k tail
          return (⟨Fin.tail f,(p.fits_iff _).mp h⟩, f 0) :: t
        else none) := by
  cases bits
  · contradiction
  · rfl

lemma readRows_spec {k : ℕ} {bits : List Bool} {t : p.Table}
    (h : p.readRows k bits = some t) :
    t.length ≤ k ∧ (∀ e ∈ t, e.2 < 2^p.fieldBits) ∧
      bits.length = t.length * ((m+1)*p.fieldBits) := by
  induction k generalizing bits t with
  | zero => cases bits <;> simp [readRows] at h; simp [h]
  | succ k ih =>
    cases bits with
    | nil => simp [readRows] at h; simp [h]
    | cons b bs =>
      cases hr : readFields p.fieldBits (m+1) (b::bs) with
      | none => simp [readRows,hr] at h
      | some r =>
        obtain ⟨f,tail⟩ := r
        obtain ⟨hf,hl⟩ := readFields_spec hr
        by_cases hv : p.fits (Fin.tail f) = true
        · cases ht : p.readRows k tail with
          | none => simp [readRows,hr,hv,ht] at h
          | some u =>
            obtain ⟨hu,hc,hn⟩ := ih ht
            simp [readRows,hr,hv,ht] at h
            subst t
            refine ⟨Nat.succ_le_succ hu,?_,?_⟩
            · intro e he
              rcases List.mem_cons.mp he with rfl|he
              · exact hf 0
              · exact hc _ he
            · rw [hl,hn,List.length_cons]; ring
        · simp [readRows,hr,hv] at h

theorem decode_encode (t : p.Table) (hl : t.length ≤ p.rowLimit)
    (hc : ∀ e ∈ t, e.2 ≤ p.largestEntry) :
    p.decode (p.encode t).1 = some t := by
  unfold decode encode
  generalize p.rowLimit = k at hl ⊢
  induction t generalizing k with
  | nil => cases k <;> rfl
  | cons e t ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hne : (p.putRows (e::t) ([],0)).1 ≠ [] := by
        intro h
        have hv := (p.encode_size (e::t)).1
        unfold encode at hv
        rw [h,List.length_nil] at hv
        simp [fieldBits] at hv
      have he : ∀ i, p.rowFields e i < 2 ^ p.fieldBits := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (hc e (List.mem_cons_self ..)).trans_lt p.field_fits
        · exact (p.roll_le e.1 j).trans_lt p.field_fits
      have hf := (p.fits_iff _).mpr e.1.property
      have hr := ih
        (fun a ha => hc a (List.mem_cons_of_mem _ ha)) k (Nat.le_of_succ_le_succ hl)
      rw [read_rows_cons _ _ _ hne,putRows,read_put_fields _ _ _ _ he]
      simp [rowFields,hf,hr]

end CuttingStockProblem


namespace CuttingStockProblem

variable {m : ℕ} (p : CuttingStockProblem m)

/-- An executable optimal output stream, together with the bit writes
performed by its serializer. -/
def solveBinary : Binary.Stream := p.encode p.tableSearch

/-- The rows contain exactly the support, once each, with no padding rows. -/
theorem table_support {t : p.Table} (hv : p.valid t = true) :
    (p.tableUsage t).support = (t.map Prod.fst).toFinset := by
  have hp := ((p.valid_iff t).mp hv).1.2
  clear hv
  induction t with
  | nil => simp [tableUsage]
  | cons e t ih =>
    have h : p.tableUsage (e :: t) = Finsupp.single e.1 e.2 + p.tableUsage t :=
      by simp [tableUsage]
    rw [h,List.map_cons,List.toFinset_cons,← ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))]
    ext s
    by_cases hs : s = e.1
    · subst s
      simp [Finsupp.mem_support_iff,(hp e (List.mem_cons_self ..)).1.ne']
    · simp [Finsupp.mem_support_iff,hs]

theorem solveBinary_spec :
    ∃ t : p.Table, p.decode p.solveBinary.1 = some t ∧
      (p.tableUsage t).IsOptimal p.demand ∧ ExactDemand p.demand (p.tableUsage t) ∧
      (t.map Prod.fst).Nodup ∧ (∀ e ∈ t, 0 < e.2 ∧ e.2 ≤ p.largestEntry) ∧
      (p.tableUsage t).patterns.card = t.length ∧
      (t.length : ℝ) ≤ ∑ i, Real.logb 2 ((p.demand i : ℝ) + 1) ∧
      t.length ≤ 2^m ∧ p.solveBinary.1.length = t.length * ((m+1)*p.fieldBits) ∧
      p.solveBinary.2 = p.solveBinary.1.length := by
  obtain ⟨ho,he,hl,hd,hc⟩ := p.tableSearch_spec
  refine ⟨p.tableSearch,p.decode_encode _ hl (fun e h => (hc e h).2),ho,he,hd,hc,
    ?_,(Nat.cast_le.mpr hl).trans p.rowLimit_log_bound,hl.trans p.rowLimit_parity,
    p.encode_size _⟩
  rw [cutting_stock_usage.card_patterns,p.table_support
    ((p.valid_iff _).mpr ⟨⟨hd,hc⟩,he⟩),List.toFinset_card_of_nodup hd,List.length_map]

/-- Uniform bit bound for writing the solution. No timing assumption on
the search is made. In particular, 2*m in the exponent is explicit. -/
theorem output_bit_bound :
    p.solveBinary.2 ≤ p.rowLimit * ((m+1)*p.fieldBits) ∧
    p.solveBinary.2 ≤ cutting_stock_log_factor p.largestEntry * 2^(2*m) := by
  have h := p.encode_size p.tableSearch
  have hb := p.tableSearch_spec.2.2.1
  have hfield : p.fieldBits ≤ cutting_stock_log_factor p.largestEntry := by
    unfold fieldBits cutting_stock_log_factor
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _))
  unfold solveBinary
  rw [h.2,h.1]
  refine ⟨Nat.mul_le_mul_right _ hb,?_⟩
  calc
    _ ≤ 2^m * (2^m * cutting_stock_log_factor p.largestEntry) :=
      Nat.mul_le_mul (hb.trans p.rowLimit_parity) (Nat.mul_le_mul (Nat.lt_two_pow_self) hfield)
    _ = _ := by rw [two_mul,pow_add]; ring

end CuttingStockProblem

/- Bit operations for checking the numerical data of a compact solution.
We count invocations of the three-Boolean full adder in schoolbook binary
arithmetic. This is a local cost for the dot products, not the runtime
of the enumeration, parsing, comparisons or list administration. -/
namespace CuttingStockProblem.Binary

def value : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat + 2 * value bs

def word (w x : ℕ) : List Bool := (putWord w x ([],0)).1

lemma word_length (w x : ℕ) : (word w x).length = w := by
  simpa [word] using word_measure (fun s => s.1.length) (fun _ _ => rfl) w x ([],0)

lemma value_word (w x : ℕ) (h : x < 2^w) : value (word w x) = x := by
  induction w generalizing x with
  | zero => simpa [word,putWord,value] using (show x = 0 by simpa using h).symm
  | succ w ih =>
    rw [pow_succ] at h
    change (decide (x%2 = 1)).toNat + 2 * value (word w (x/2)) = x
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)]
    by_cases he : x%2 = 1
    · simp [he]; omega
    · simp [he]; omega

def fullAdder (a b c : Bool) : Bool × Bool :=
  (xor (xor a b) c, (a && b) || (c && xor a b))

lemma fullAdder_spec (a b c : Bool) :
    (fullAdder a b c).1.toNat + 2 * (fullAdder a b c).2.toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Process k columns, then return the last carry bit as well. -/
def add : ℕ → List Bool → List Bool → Bool → Stream
  | 0, _, _, c => ([c],0)
  | k+1, x, y, c =>
    let h := fullAdder (x.headD false) (y.headD false) c
    let rest := add k x.tail y.tail h.2
    (h.1 :: rest.1, rest.2+1)

lemma add_spec (k : ℕ) (x y : List Bool) (c : Bool) (hx : x.length ≤ k) (hy : y.length ≤ k) :
    value (add k x y c).1 = value x + value y + c.toNat ∧
      (add k x y c).1.length = k+1 ∧ (add k x y c).2 = k := by
  induction k generalizing x y c with
  | zero =>
    simp at hx hy
    simp [hx,hy,add,value]
  | succ k ih =>
    have hv (z : List Bool) : value z = (z.headD false).toNat + 2 * value z.tail := by
      cases z <;> rfl
    let h := fullAdder (x.headD false) (y.headD false) c
    obtain ⟨hr,hl,hc⟩ := ih x.tail y.tail h.2
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
    have hh : h.1.toNat + 2*h.2.toNat = _ := fullAdder_spec (x.headD false) (y.headD false) c
    change value (h.1 :: (add k x.tail y.tail h.2).1) = _ ∧
      (h.1 :: (add k x.tail y.tail h.2).1).length = _ ∧ (add k x.tail y.tail h.2).2 + 1 = _
    rw [value,hr,List.length_cons,hl,hc]
    exact ⟨by have hx' := hv x; have hy' := hv y; omega,rfl,rfl⟩

/-- Shift and add the multiplicand selected by each bit, with explicit
zero extension. The full-adder count for lengths l and w is l(l+w). -/
def mul : List Bool → List Bool → Stream
  | [], _ => ([],0)
  | b::xs, y =>
    let r := mul xs y
    let v := add (2*xs.length+y.length+1) (if b then y else []) (false :: r.1) false
    (v.1,r.2+v.2)

lemma mul_spec (x y : List Bool) :
    value (mul x y).1 = value x * value y ∧
    (mul x y).1.length ≤ 2*x.length+y.length ∧
    (mul x y).2 = x.length*(x.length+y.length) := by
  induction x with
  | nil => simp [mul,value]
  | cons b xs ih =>
    obtain ⟨hv,hl,hc⟩ := ih
    obtain ⟨ha,hb,hd⟩ := add_spec (2*xs.length+y.length+1)
      (if b then y else []) (false :: (mul xs y).1) false
      (by split; · omega
          · exact Nat.zero_le _) (by rw [List.length_cons]; omega)
    simp only [mul,ha,hb,hd,hv,hc,value,List.length_cons]
    refine ⟨?_,by omega,by ring⟩
    cases b <;> simp [value] <;> ring

/-- Evaluate a dot product by schoolbook multiplication and addition.
The second component adds the cell counts returned by those computations. -/
def dot (w : ℕ) : List (ℕ × ℕ) → Stream
  | [] => ([],0)
  | (a,b)::t =>
    let u := mul (word w a) (word w b)
    let v := dot w t
    let z := add (3*w+t.length) u.1 v.1 false
    (z.1, u.2+v.2+z.2)

lemma dot_spec (w : ℕ) (pairs : List (ℕ × ℕ))
    (h : ∀ e ∈ pairs, e.1 < 2^w ∧ e.2 < 2^w) :
    value (dot w pairs).1 = (pairs.map fun e => e.1 * e.2).sum ∧
    (dot w pairs).1.length ≤ 3*w + pairs.length ∧
    2 * (dot w pairs).2 + pairs.length =
      pairs.length * (4*w^2 + 6*w + pairs.length) := by
  induction pairs with
  | nil => simp [dot,value]
  | cons e t ih =>
    rcases e with ⟨a,b⟩
    obtain ⟨ha,hb⟩ := h (a,b) (List.mem_cons_self ..)
    obtain ⟨hm,hl,hc⟩ := mul_spec (word w a) (word w b)
    rw [value_word w a ha,value_word w b hb] at hm
    rw [word_length,word_length] at hl hc
    obtain ⟨ht,hti,htc⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨hv,hv',hc'⟩ := add_spec (3*w+t.length)
      (mul (word w a) (word w b)).1 (dot w t).1 false (by omega) hti
    simp only [dot,hv,hv',hc',hm,ht,hc,List.map_cons,List.sum_cons,List.length_cons]
    exact ⟨by simp,by omega,by nlinarith⟩

end CuttingStockProblem.Binary

namespace CuttingStockProblem.Binary

def cells (w n : ℕ) := (n * (4*w^2 + 6*w + n) - n) / 2

lemma dot_result (w : ℕ) (pairs : List (ℕ × ℕ))
    (h : ∀ e ∈ pairs, e.1 < 2^w ∧ e.2 < 2^w) :
    value (dot w pairs).1 = (pairs.map fun e => e.1 * e.2).sum ∧
    (dot w pairs).2 = cells w pairs.length := by
  obtain ⟨hv,_,hc⟩ := dot_spec w pairs h
  exact ⟨hv,by unfold cells; omega⟩

/-- Evaluate a list of dot products and accumulate actual adder calls. -/
def batch {α : Type} (w : ℕ) (terms : α → List (ℕ × ℕ)) :
    List α → List ℕ × ℕ
  | [] => ([],0)
  | a::as =>
    let u := dot w (terms a)
    let tail := batch w terms as
    (value u.1 :: tail.1, u.2 + tail.2)

lemma batch_spec {α : Type} (w : ℕ) (terms : α → List (ℕ × ℕ)) (xs : List α)
    (n : ℕ) (f : α → ℕ)
    (h : ∀ a ∈ xs, (terms a).length = n ∧
      (∀ e ∈ terms a, e.1 < 2^w ∧ e.2 < 2^w) ∧
      ((terms a).map fun e => e.1 * e.2).sum = f a) :
    batch w terms xs = (xs.map f,xs.length * cells w n) := by
  induction xs with
  | nil => simp [batch]
  | cons a xs ih =>
    obtain ⟨hn,he,hf⟩ := h a (List.mem_cons_self ..)
    obtain ⟨hv,hc⟩ := dot_result w (terms a) he
    rw [batch,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp only [hv,hc,hf,hn,List.map_cons,List.length_cons,Nat.succ_mul,add_comm]

end CuttingStockProblem.Binary

namespace CuttingStockProblem
open Binary

variable {m : ℕ} (p : CuttingStockProblem m)

def widthTerms (e : p.Roll × ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun i => (p.width i, e.1.val i)

def supplyTerms (t : p.Table) (i : Fin m) : List (ℕ × ℕ) :=
  t.map fun e => (e.1.val i,e.2)

def totalTerms (t : p.Table) := t.map fun e => (1,e.2)

def tally (t : p.Table) : Bool × ℕ × ℕ :=
  let widths := batch p.fieldBits p.widthTerms t
  let counts := batch p.fieldBits (p.supplyTerms t) (List.finRange m)
  let total := dot p.fieldBits (p.totalTerms t)
  (widths.1.all (fun n => decide (n ≤ p.stockWidth)) &&
    decide (counts.1 = List.ofFn p.demand), value total.1, widths.2+counts.2+total.2)

/-- Check widths, exact demand and objective on a decoded table.
The last result measures the dot products only. -/
def checkBinary (bits : List Bool) := (p.decode bits).map p.tally

lemma tally_result (t : p.Table) (hb : ∀ e ∈ t, e.2 < 2^p.fieldBits) :
    p.tally t = (decide (List.ofFn (p.supplied t) = List.ofFn p.demand),(p.tableUsage t).objective,
      t.length * cells p.fieldBits m + (m+1) * cells p.fieldBits t.length) := by
  let widths := fun e : p.Roll × ℕ => ∑ i, p.width i * e.1.val i
  have hw : batch p.fieldBits p.widthTerms t =
      (t.map widths,t.length * cells p.fieldBits m) := by
    apply batch_spec
    intro e _
    refine ⟨by simp [widthTerms],?_,by simp [widthTerms,widths,List.map_ofFn,List.sum_ofFn]⟩
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨((p.width_le_stockWidth i).trans (le_max_left _ _)).trans_lt p.field_fits,
      (p.roll_le e.1 i).trans_lt p.field_fits⟩
  have hs : batch p.fieldBits (p.supplyTerms t) (List.finRange m) =
      (List.ofFn (p.supplied t),m * cells p.fieldBits t.length) := by
    have hh := batch_spec p.fieldBits (p.supplyTerms t) (List.finRange m)
      t.length (p.supplied t)
    rw [List.length_finRange, ← List.ofFn_eq_map] at hh
    apply hh
    intro i _
    refine ⟨by simp [supplyTerms],?_,?_⟩
    · intro z hz
      obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hz
      exact ⟨(p.roll_le e.1 i).trans_lt p.field_fits,hb e hm⟩
    · simp [supplyTerms,supplied,Function.comp_def]
  have htot : ∀ e ∈ p.totalTerms t, e.1 < 2^p.fieldBits ∧ e.2 < 2^p.fieldBits := by
    intro z hz
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hz
    exact ⟨one_lt_pow₀ (by decide) (Nat.succ_ne_zero _),hb e hm⟩
  obtain ⟨hv,hc⟩ := dot_result p.fieldBits _ htot
  have hok : (t.map widths).all (fun n => decide (n ≤ p.stockWidth)) = true := by
    rw [List.all_eq_true]
    intro n hn
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hn
    exact decide_eq_true ((mem_cutting_patterns_iff _ _ _).mp e.1.property)
  unfold tally
  simp only [hw,hs,hv,hc,table_objective]
  simp [hok,totalTerms,countRolls,Function.comp_def,add_assoc,add_mul]

/-- Correctness for any successfully decoded bit string, including
tables with inexact demand. The Boolean concerns feasibility with
equality only. Optimality is established separately for solveBinary. -/
theorem checkBinary_spec {bits : List Bool} {t : p.Table} (h : p.decode bits = some t) :
    t.length ≤ p.rowLimit ∧ bits.length = t.length * ((m+1)*p.fieldBits) ∧
    ∃ ok : Bool, (ok = true ↔ ExactDemand p.demand (p.tableUsage t)) ∧
      p.checkBinary bits = some (ok,(p.tableUsage t).objective,
        t.length * cells p.fieldBits m + (m+1) * cells p.fieldBits t.length) := by
  obtain ⟨hl,hb,hn⟩ := p.readRows_spec h
  refine ⟨hl,hn,_,?_,by rw [checkBinary,h,Option.map_some,p.tally_result t hb]⟩
  rw [decide_eq_true_eq, List.ofFn_injective.eq_iff,funext_iff,p.table_exact]

lemma tally_spec (t : p.Table) (he : ExactDemand p.demand (p.tableUsage t))
    (hb : ∀ e ∈ t, e.2 ≤ p.largestEntry) :
    p.tally t = (true,(p.tableUsage t).objective,
      t.length * cells p.fieldBits m + (m+1) * cells p.fieldBits t.length) := by
  rw [p.tally_result t (fun e hm => (hb e hm).trans_lt p.field_fits),
    funext ((p.table_exact t).mp he),decide_eq_true rfl]

theorem checkBinary_solveBinary :
    p.checkBinary p.solveBinary.1 = some (true,(p.tableUsage p.tableSearch).objective,
      p.tableSearch.length * cells p.fieldBits m +
        (m+1)*cells p.fieldBits p.tableSearch.length) := by
  obtain ⟨_,he,hl,_,hc⟩ := p.tableSearch_spec
  have h := fun e h => (hc e h).2
  rw [checkBinary,solveBinary,p.decode_encode p.tableSearch hl h,Option.map_some,p.tally_spec _ he h]

end CuttingStockProblem

namespace CuttingStockProblem

variable {m : ℕ} (p : CuttingStockProblem m)

/-- The compact benchmark, reporting the solution, bit writes, width
decisions and table decisions from a single exhaustive computation. -/
def compactRun : Binary.Stream × ℕ × ℕ :=
  let r := p.catalogue
  let ts := p.checkTables (plans (p.rowsFrom r.1) p.rowLimit)
  (p.encode ((ts.1.argmin p.countRolls).getD []), r.2, ts.2)

theorem compactRun_spec :
    p.compactRun.1 = p.solveBinary ∧
    p.compactRun.2.1 = (p.stockWidth+1)^m ∧
    p.compactRun.2.2 = testCount (p.rolls.length * p.largestEntry) p.rowLimit := by
  refine ⟨rfl,p.width_checks,?_⟩
  change (p.checkTables (plans p.tableRows p.rowLimit)).2 = _
  rw [checkTables_eq]
  have h : p.tableRows.length = p.rolls.length * p.largestEntry := by
    simp [tableRows,rowsFrom,List.length_flatMap,List.map_const',List.sum_replicate]
  simp only [plans_length,h]

theorem compact_checks_not_fast :
    ¬ HasLogEntryExponentialRunningTime (fun p : CuttingStockProblem 1 =>
      p.compactRun.2.1 + p.compactRun.2.2) :=
  width_sweep_not_fast _ fun q => q.compactRun_spec.2.1.symm.le.trans (Nat.le_add_right _ _)

end CuttingStockProblem

namespace CuttingStockProblem
open Binary

variable {m : ℕ} (p : CuttingStockProblem m)

/-- A uniform bound for the adder calls in one dot product, given an
upper bound d on the number of terms and nonempty fields. -/
lemma Binary.cells_le {w n d : ℕ} (hw : 1 ≤ w) (hd : 1 ≤ d) (hn : n ≤ d) :
    cells w n ≤ 11 * d^2 * w^2 := by
  have hw' : w ≤ w^2 := by simpa [sq] using Nat.mul_le_mul_left w hw
  have hh : w^2 ≤ d*w^2 := Nat.le_mul_of_pos_left _ hd
  have hd' : n ≤ d*w^2 := hn.trans (Nat.le_mul_of_pos_right _ (hw.trans hw'))
  calc
    cells w n ≤ n * (4*w^2 + 6*w + n) :=
      (Nat.div_le_self _ 2).trans (Nat.sub_le _ _)
    _ ≤ d * (11 * (d*w^2)) := Nat.mul_le_mul hn (by omega)
    _ = _ := by ring

/-- On the solver's output the dot products used for rechecking take
at most this many single-bit full-adder calls. This measures neither
the enumeration nor the other operations of the checker. -/
theorem checkBinary_adder_bound :
    ∃ cost, p.checkBinary p.solveBinary.1 =
      some (true,(p.tableUsage p.tableSearch).objective,cost) ∧
      cost ≤ 22 * 2^(3*m) * p.fieldBits^2 := by
  refine ⟨_,p.checkBinary_solveBinary,?_⟩
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have ht := p.tableSearch_spec.2.2.1.trans p.rowLimit_parity
  have hw : 1 ≤ p.fieldBits := Nat.succ_pos _
  have hd : 1 ≤ 2^m := Nat.two_pow_pos _
  refine (Nat.add_le_add (Nat.mul_le_mul ht (cells_le hw hd (Nat.le_of_succ_le hm)))
    (Nat.mul_le_mul hm (cells_le hw hd ht))).trans ?_
  rw [show 3*m = m*3 by omega, pow_mul]
  exact le_of_eq (by ring)

end CuttingStockProblem

namespace CuttingStockProblem

/-- A family with exactly two feasible patterns (zero and one), so that
the catalogue stays fixed while the multiplicity changes. -/
def unitProblem (b : ℕ) : CuttingStockProblem 1 :=
  ⟨fun _ => 1,1,fun _ => b,fun _ => Nat.one_pos,fun _ => le_rfl⟩

def unitTable (b : ℕ) : (unitProblem b).Table :=
  [(⟨fun _ => 1,by rw [mem_cutting_patterns_iff]; simp [unitProblem]⟩,b)]

theorem unitTable_optimal (b : ℕ) :
    ((unitProblem b).tableUsage (unitTable b)).IsOptimal (unitProblem b).demand ∧
    ((unitProblem b).tableUsage (unitTable b)).objective = b := by
  have he : ExactDemand (unitProblem b).demand ((unitProblem b).tableUsage (unitTable b)) :=
    ((unitProblem b).table_exact _).mpr (by simp [unitTable,supplied,unitProblem])
  have ho : ((unitProblem b).tableUsage (unitTable b)).objective = b := by
    rw [table_objective]; simp [countRolls,unitTable]
  refine ⟨⟨he.feasible, fun y hy => ?_⟩,ho⟩
  have h := (cutting_stock_usage.feasible_iff _ _).mp hy 0
  rw [← supportWeightedSum_eq_patternsWeightedSum] at h
  rw [ho,objective_eq_supportSum,Finsupp.sum]
  refine h.trans (Finset.sum_le_sum fun s _ => ?_)
  have hs := (mem_cutting_patterns_iff _ _ _).mp s.property
  simp [unitProblem] at hs
  exact (Nat.mul_le_mul_right _ hs).trans_eq (Nat.one_mul _)

/-- A single row suffices for any positive unit demand. Even with
constant widths, the exhaustive search tests at least b+1 tables. -/
theorem unit_cost (b : ℕ) (hb : 1 ≤ b) :
    (unitProblem b).largestEntry = b ∧
    (unitProblem b).decode ((unitProblem b).encode (unitTable b)).1 = some (unitTable b) ∧
    ((unitProblem b).encode (unitTable b)).2 = 2*(b.log2+1) ∧
    b+1 ≤ (unitProblem b).compactRun.2.2 := by
  let q := unitProblem b
  have ha : q.largestEntry = b := by
    simp [q,unitProblem,largestEntry,Finset.univ_unique,max_eq_right hb]
  have hlim : 1 ≤ q.rowLimit := by
    rw [rowLimit,demandBox_eq]
    simp only [q,unitProblem,Fin.prod_univ_one]
    apply le_min
    · apply (Nat.le_log2 (Nat.succ_ne_zero b)).mpr
      omega
    · decide
  refine ⟨ha,q.decode_encode _ (by simpa [unitTable] using hlim)
    (by rw [ha]; simp [unitTable]),?_,?_⟩
  · rw [(q.encode_size _).2,(q.encode_size _).1,fieldBits,ha]
    simp [unitTable]
  · rw [q.compactRun_spec.2.2,ha]
    have hr : 1 ≤ q.rolls.length :=
      List.length_pos_of_mem (q.mem_rolls ⟨fun _ => 1,by
        rw [mem_cutting_patterns_iff]; simp [q,unitProblem]⟩)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show q.rowLimit ≠ 0 by omega)
    rw [hk,testCount]
    have ht : 1 ≤ testCount (q.rolls.length*b) k := by cases k <;> simp [testCount]
    exact Nat.succ_le_succ ((Nat.le_mul_of_pos_left b hr).trans (Nat.le_mul_of_pos_left _ ht))

/-- An implementation-specific check on the exhaustive search. Even
fixing w = W = 1, its table count cannot have any fixed polynomial
bound in the bit length. This makes no claim about other solvers. -/
theorem compact_table_checks_not_polylog :
    ¬ ∃ C d : ℕ, ∀ b : ℕ, (unitProblem b).compactRun.2.2 ≤
      C * (cutting_stock_log_factor (unitProblem b).largestEntry)^d := by
  rintro ⟨C,d,h⟩
  let k := 2*(C+d)+4
  let n := 2^k-1
  have hk : (k+1)*(C+d+1) < 2^k := linear_lt_pow _
  have hs : C+k*d < n := by
    unfold n
    have hpos : 0 < k := by unfold k; omega
    have hh : C+k*d+1 < (k+1)*(C+d+1) := by nlinarith
    omega
  have hn : 1 < 2^n := one_lt_pow₀ Nat.one_lt_two (by omega)
  obtain ⟨ha,_,_,hb⟩ := unit_cost (2^n-1) (by omega)
  have he := hb.trans (h _)
  rw [ha,cutting_stock_log_factor,Nat.sub_add_cancel hn.le,Nat.log2_eq_log_two,
    Nat.log_pow Nat.one_lt_two,show n+1 = 2^k from Nat.sub_add_cancel (Nat.two_pow_pos _),
    ← pow_mul] at he
  have hu : C * 2^(k*d) ≤ 2^(C+k*d) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
  exact (not_lt_of_ge (he.trans hu)) (Nat.pow_lt_pow_right Nat.one_lt_two hs)

end CuttingStockProblem
