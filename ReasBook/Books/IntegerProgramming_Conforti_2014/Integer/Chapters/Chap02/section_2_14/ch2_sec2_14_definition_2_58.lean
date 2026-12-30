/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_58.LotSizing

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FunProp

public section

/-!
Lot-sizing MILP formulation.

This item is formalized by the reusable owner namespace `LotSizing`, with source-facing
feasibility predicate `LotSizing.feasible`, objective `LotSizing.objective`, and attained-value
set `LotSizing.objectiveValues`.
-/

/- Definition 2.58 (Lot-sizing: MILP): the textbook feasibility constraints are formalized by
`LotSizing.feasible`, the lot-sizing objective by `LotSizing.objective`, and the attained-value
set by `LotSizing.objectiveValues`. -/
#check LotSizing.feasible
#check LotSizing.objective
#check LotSizing.objectiveValues

/- Definition 2.58 (Lot-sizing: MILP): a real number `r` belongs to
`LotSizing.objectiveValues d f p i M s0` exactly when there are production variables
`q : Fin n → ℝ`, an inventory path `stock : Fin (n + 1) → ℝ`, and setup variables
`y : Fin n → ℝ` satisfying `LotSizing.feasible d M s0 q stock y` and attaining objective value
`r`. This is the canonical companion theorem for `LotSizing.objectiveValues`. -/
#check LotSizing.mem_objectiveValues_iff

namespace LotSizing

variable {n : ℕ}

/-- The actual uncapacitated problem. Setup cost is incurred exactly
when production is positive. -/
def uncapacitated (d : Fin n → ℝ) (s0 : ℝ) (q : Fin n → ℝ) (s : Fin (n+1) → ℝ) : Prop :=
  s 0 = s0 ∧ ∀ t : Fin n, s t.succ = s t.castSucc + q t - d t ∧ 0 ≤ q t ∧ 0 ≤ s t.succ

noncomputable def setup (q : Fin n → ℝ) (t : Fin n) : ℝ := if q t = 0 then 0 else 1

/-- Demand still to be met at the beginning of the indicated period. -/
noncomputable def remaining (d : Fin n → ℝ) (k : Fin (n+1)) : ℝ :=
  ∑ t : Fin n, if k.val ≤ t.val then d t else 0

theorem remaining_step (d : Fin n → ℝ) (t : Fin n) :
    remaining d t.castSucc = remaining d t.succ + d t := by
  have h (j : Fin n) :
      (if t.castSucc.val ≤ j.val then d j else 0) =
        (if t.succ.val ≤ j.val then d j else 0) + (if j = t then d j else 0) := by
    by_cases he : j = t
    · subst j; simp
    · have heq : t.castSucc.val ≤ j.val ↔ t.succ.val ≤ j.val := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      simp only [heq, if_neg he, add_zero]
  unfold remaining
  simp only [h, Finset.sum_add_distrib]
  simp

/-- Clip stocks by unused initial stock plus remaining demand. Balances
then prescribe production, which can only decrease. -/
theorem truncate {d q : Fin n → ℝ} {s0 : ℝ} {s : Fin (n+1) → ℝ}
    (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0) (h : uncapacitated d s0 q s) :
    ∃ u v, feasible d (fun _ => remaining d 0) s0 u v (setup u) ∧
      (∀ t, u t ≤ q t) ∧ (∀ t : Fin n, v t.succ ≤ s t.succ) := by
  let cap (k : Fin (n+1)) := s0 + remaining d k
  let v (k : Fin (n+1)) := min (s k) (cap k)
  let u (t : Fin n) := v t.succ + d t - v t.castSucc
  have hr (k : Fin (n+1)) : 0 ≤ remaining d k :=
    Finset.sum_nonneg fun j _ => by split <;> simp [hd j]
  have hs' (k : Fin (n+1)) : 0 ≤ s k := by
    refine Fin.cases ?_ ?_ k
    · rw [h.1]; exact hs
    · intro t; exact (h.2 t).2.2
  have hv (k : Fin (n+1)) : 0 ≤ v k := le_min (hs' k) (add_nonneg hs (hr k))
  have hvstep (t : Fin n) : v t.succ + d t = min (s t.castSucc + q t) (cap t.castSucc) := by
    dsimp [v,cap]
    rw [(h.2 t).1, remaining_step, ← min_add_add_right, sub_add_cancel, add_assoc]
  have hu (t : Fin n) : 0 ≤ u t ∧ u t ≤ q t ∧ u t ≤ remaining d 0 := by
    have h0 := (h.2 t).2.1
    have h1 : v t.castSucc ≤ s t.castSucc := min_le_left _ _
    have h2 : v t.castSucc ≤ cap t.castSucc := min_le_right _ _
    dsimp [u]
    rw [hvstep]
    refine ⟨sub_nonneg.mpr (le_min (by linarith) h2), ?_, ?_⟩
    · rcases le_total (s t.castSucc) (cap t.castSucc) with he | he
      · have hx : v t.castSucc = s t.castSucc := min_eq_left he
        rw [hx]
        linarith [min_le_left (s t.castSucc + q t) (cap t.castSucc)]
      · have hx : v t.castSucc = cap t.castSucc := min_eq_right he
        rw [hx]
        linarith [min_le_right (s t.castSucc + q t) (cap t.castSucc)]
    · have hm (k : Fin (n+1)) : s0 + remaining d k ≤ s k + remaining d 0 := by
        induction k using Fin.induction with
        | zero => rw [h.1]
        | succ k ih =>
          rw [remaining_step] at ih
          rw [(h.2 k).1]
          linarith [(h.2 k).2.1]
      have ht := min_le_right (s t.castSucc + q t) (cap t.castSucc)
      dsimp [v,cap] at ht ⊢
      rcases le_total (s t.castSucc) (s0 + remaining d t.castSucc) with he | he
      · rw [min_eq_left he]; linarith [hm t.castSucc]
      · rw [min_eq_right he]; linarith [hr 0]
  refine ⟨u,v,feasible_iff.mpr ⟨?_,?_,?_,fun t => hv _,?_⟩,fun t => (hu t).2.1,fun t => min_le_left _ _⟩
  · dsimp [v,cap]; rw [h.1, min_eq_left (by linarith [hr 0])]
  · intro t; dsimp [u]; ring
  · intro t
    refine ⟨(hu t).1, ?_⟩
    by_cases he : u t = 0
    · simp [setup,he]
    · simpa [setup,he] using (hu t).2.2
  · intro t; unfold setup; split <;> simp

/-- Exercise 2.18. The MILP with the sum of demands as its production
bound attains exactly the same cost budgets as uncapacitated production.
No upper bound on the input production plan is assumed. -/
theorem exercise_2_18 (d f p i : Fin n → ℝ) (s0 b : ℝ)
    (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0)
    (hf : ∀ t, 0 ≤ f t) (hp : ∀ t, 0 ≤ p t) (hi : ∀ t, 0 ≤ i t) :
    (∃ q s, uncapacitated d s0 q s ∧ objective f p i q s (setup q) ≤ b) ↔
    ∃ r ∈ objectiveValues d f p i (fun _ => ∑ t, d t) s0, r ≤ b := by
  have ht : remaining d 0 = ∑ t, d t := by simp [remaining]
  constructor
  · rintro ⟨q,s,hq,hb⟩
    obtain ⟨u,v,hu,h1,h2⟩ := truncate hd hs hq
    rw [ht] at hu
    refine ⟨_,mem_objectiveValues_iff.mpr ⟨u,v,setup u,hu,rfl⟩, le_trans ?_ hb⟩
    rw [objective_def, objective_def]
    refine Finset.sum_le_sum ?_
    intro t _
    have hset : setup u t ≤ setup q t := by
      by_cases hq0 : q t = 0
      · have hu0 := le_antisymm ((h1 t).trans hq0.le) (feasible_production_bounds hu t).1
        simp [setup,hq0,hu0]
      · simp only [setup, if_neg hq0]
        split <;> simp
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hset (hf t))
      (mul_le_mul_of_nonneg_left (h1 t) (hp t))) (mul_le_mul_of_nonneg_left (h2 t) (hi t))
  · rintro ⟨r,hr,hb⟩
    obtain ⟨q,s,y,h,rfl⟩ := mem_objectiveValues_iff.mp hr
    refine ⟨q,s,⟨feasible_initial h,fun t => ⟨feasible_balance h t,
      (feasible_production_bounds h t).1, feasible_inventory_nonneg h t⟩⟩, le_trans ?_ hb⟩
    rw [objective_def, objective_def]
    apply Finset.sum_le_sum
    intro t _
    have hy : setup q t ≤ y t := by
      rcases feasible_setup_binary h t with he | he
      · have hb' := feasible_production_bounds h t
        rw [he,mul_zero] at hb'
        simp [setup, he, le_antisymm hb'.2 hb'.1]
      · rw [he]; unfold setup; split <;> simp
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (hf t)) le_rfl) le_rfl

/-- The original free parameter M=0 can discard a feasible unit-demand plan. -/
theorem exercise_2_18_zero_M :
    uncapacitated (fun _ : Fin 1 => 1) 0 (fun _ => 1) (fun _ => 0) ∧
    ¬ ∃ q s y, feasible (fun _ : Fin 1 => 1) (fun _ => 0) 0 q s y := by
  constructor
  · simp [uncapacitated]
  · rintro ⟨q,s,y,h⟩
    have h0 := feasible_initial h
    have h1 := feasible_balance h 0
    have h2 := feasible_inventory_nonneg h 0
    have h3 := (feasible_production_bounds h 0).2
    rw [Fin.castSucc_zero] at h1
    linarith

/-! Exercise 2.18 with signed costs.  The setup indicator is still determined by
actual production, as in Section 2.10.  The last holding rate can be set to zero
if no charge is assessed after the planning horizon. -/

noncomputable def marginal (p i : Fin n → ℝ) (t : Fin n) : ℝ :=
  p t + remaining i t.castSucc

def withinBudget (d f p i : Fin n → ℝ) (s0 b : ℝ) : Prop :=
  ∃ q s, uncapacitated d s0 q s ∧ objective f p i q s (setup q) ≤ b

variable {d f p i q u y : Fin n → ℝ} {s0 b : ℝ} {s v : Fin (n+1) → ℝ}

theorem feasible.actual (h : feasible d u s0 q s y) : uncapacitated d s0 q s :=
  ⟨feasible_initial h,fun t => ⟨feasible_balance h t,(feasible_production_bounds h t).1,
    feasible_inventory_nonneg h t⟩⟩

/-- Summation by parts, with initial inventory fixed but terminal inventory free. -/
theorem cost_identity (h : uncapacitated d s0 q s) (f p i y : Fin n → ℝ) :
    objective f p i q s y = remaining i 0 * s0 +
      ∑ t, (f t * y t + marginal p i t * q t - remaining i t.castSucc * d t) := by
  let F := fun k : Fin (n+1) => remaining i k * s k
  have end0 : F (Fin.last n) = 0 := by
    have hr : remaining i (Fin.last n) = 0 :=
      Finset.sum_eq_zero fun t _ => if_neg (by simp)
    simp [F,hr]
  have tel : ∑ t : Fin n, (F t.castSucc - F t.succ) = remaining i 0 * s0 := by
    have e : (∑ t : Fin n, F t.castSucc) + F (Fin.last n) =
        F 0 + ∑ t : Fin n, F t.succ := by
      rw [← Fin.sum_univ_castSucc, ← Fin.sum_univ_succ]
    rw [end0,add_zero] at e
    rw [Finset.sum_sub_distrib,e,add_sub_cancel_right]
    simp [F,h.1]
  rw [objective_def,← tel,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  dsimp [F,marginal]
  rw [(h.2 t).1,remaining_step]
  ring

/-- Increasing any subset of production amounts preserves feasibility,
since there is no upper bound on stock or terminal stock equation. -/
theorem increase (h : uncapacitated d s0 q s) (le : ∀ t, q t ≤ u t) :
    ∃ v, uncapacitated d s0 u v := by
  let v : Fin (n+1) → ℝ := Fin.induction s0 (fun t a => a + u t - d t)
  have e (t : Fin n) : v t.succ = v t.castSucc + u t - d t := by simp [v]
  have hv (k) : s k ≤ v k := by
    induction k using Fin.induction with
    | zero => simp [v,h.1]
    | succ k ih => rw [e,(h.2 k).1]; linarith [le k]
  exact ⟨v,by simp [v],fun t => ⟨e t,(h.2 t).2.1.trans (le t),(h.2 t).2.2.trans (hv _)⟩⟩

theorem cost_mono (h : uncapacitated d s0 q s) (k : uncapacitated d s0 u v)
    (hg : ∀ t, 0 ≤ marginal p i t) (le : ∀ t, q t ≤ u t)
    {w : Fin n → ℝ} (hf : ∀ t, f t * y t ≤ f t * w t) :
    objective f p i q s y ≤ objective f p i u v w := by
  rw [cost_identity h,cost_identity k]
  exact add_le_add le_rfl (Finset.sum_le_sum fun t _ =>
    sub_le_sub (add_le_add (hf t) (mul_le_mul_of_nonneg_left (le t) (hg t))) le_rfl)

/-- The original total-demand MILP also works with either sign of the unit
rates whenever the total marginal cost through the horizon is nonnegative. -/
theorem budget_iff_of_nonneg_setup (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ marginal p i t) :
    withinBudget d f p i s0 b ↔
      ∃ r ∈ objectiveValues d f p i (fun _ => ∑ t, d t) s0, r ≤ b := by
  constructor
  · rintro ⟨q,s,h,hb⟩
    obtain ⟨u,v,k,le,_⟩ := truncate hd hs h
    rw [show remaining d 0 = ∑ t, d t by simp [remaining]] at k
    refine ⟨_,mem_objectiveValues_iff.mpr ⟨u,v,setup u,k,rfl⟩,
      (cost_mono k.actual h hg le ?_).trans hb⟩
    intro t
    apply mul_le_mul_of_nonneg_left _ (hf t)
    by_cases e : q t = 0
    · have eu := le_antisymm ((le t).trans e.le) (feasible_production_bounds k t).1
      simp [setup,e,eu]
    simp only [setup,if_neg e]
    split <;> simp
  rintro ⟨r,hr,hb⟩
  obtain ⟨q,s,y,h,rfl⟩ := mem_objectiveValues_iff.mp hr
  refine ⟨q,s,h.actual,(cost_mono h.actual h.actual hg (fun _ => le_rfl) ?_).trans hb⟩
  intro t
  apply mul_le_mul_of_nonneg_left _ (hf t)
  rcases feasible_setup_binary h t with e|e
  · have l := feasible_production_bounds h t
    rw [e,mul_zero] at l
    simp [setup,e,le_antisymm l.2 l.1]
  rw [e]; unfold setup; split <;> simp

/-- Extra units at one period continue to incur all subsequent holding
rates. A negative net rate makes every budget attainable. -/
theorem unbounded_of_marginal_neg (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0)
    (j : Fin n) (hj : marginal p i j < 0) (f : Fin n → ℝ) (b : ℝ) :
    withinBudget d f p i s0 b := by
  let y := fun t => if t = j then (1:ℝ) else setup d t
  let s := fun _ : Fin (n+1) => s0
  have h : uncapacitated d s0 d s := ⟨rfl,fun t => ⟨by simp [s],hd t,hs⟩⟩
  let a := objective f p i d s y
  obtain ⟨r,hr⟩ := exists_gt (max 0 ((a-b) / (-marginal p i j)))
  obtain ⟨pos,lt⟩ := max_lt_iff.mp hr
  have cost := (div_lt_iff₀ (neg_pos.mpr hj)).mp lt
  let u := fun t => d t + if t = j then r else 0
  have le (t) : d t ≤ u t := by dsimp [u]; split <;> linarith
  obtain ⟨v,hv⟩ := increase h le
  have ey : setup u = y := by
    funext t
    by_cases e : t = j
    · have hp : 0 < d t + r := add_pos_of_nonneg_of_pos (hd t) pos
      simp only [setup,u,y,if_pos e,if_neg hp.ne']
    simp [setup,y,u,e]
  have ident : objective f p i u v y = a + marginal p i j * r := by
    unfold a
    rw [cost_identity hv,cost_identity h,add_assoc]
    have step (t : Fin n) :
        f t * y t + marginal p i t * u t - remaining i t.castSucc * d t =
        (f t * y t + marginal p i t * d t - remaining i t.castSucc * d t) +
        (if t = j then marginal p i j * r else 0) := by
      by_cases e : t = j
      · subst t; simp [u]; ring
      simp [u,e]
    simp_rw [step]
    rw [Finset.sum_add_distrib]
    simp
  refine ⟨u,v,hv,?_⟩
  rw [ey,ident]
  linarith

theorem unbounded_iff (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0) :
    (∀ b, withinBudget d f p i s0 b) ↔ ∃ j, marginal p i j < 0 := by
  constructor
  · intro all
    by_contra hn
    have hg (t) : 0 ≤ marginal p i t := le_of_not_gt (fun bad => hn ⟨t,bad⟩)
    let a := remaining i 0 * s0 + ∑ t, (min 0 (f t) - remaining i t.castSucc * d t)
    obtain ⟨q,s,h,hb⟩ := all (a-1)
    have lb : a ≤ objective f p i q s (setup q) := by
      rw [cost_identity h]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro t _
      have hmin : min 0 (f t) ≤ f t * setup q t := by unfold setup; split <;> simp
      linarith [mul_nonneg (hg t) (h.2 t).2.1]
    linarith
  rintro ⟨j,hj⟩
  exact unbounded_of_marginal_neg hd hs j hj f

/-- A bounded MILP for testing a given budget. Maximize δ, imposing only
weak linear inequalities. Positivity is a test on the result, never a
prescribed minimum lot size. -/
def marginMILP (d f p i : Fin n → ℝ) (s0 b δ : ℝ) (q : Fin n → ℝ)
    (s : Fin (n+1) → ℝ) (y : Fin n → ℝ) : Prop :=
  feasible d (fun _ => (∑ t, d t) + 1) s0 q s y ∧
    objective f p i q s y ≤ b ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ t, δ + y t - 1 ≤ q t

theorem marginMILP.actual {δ : ℝ} (h : marginMILP d f p i s0 b δ q s y) (pos : 0 < δ) :
    uncapacitated d s0 q s ∧ setup q = y ∧ objective f p i q s (setup q) ≤ b := by
  have e : setup q = y := by
    funext t
    rcases feasible_setup_binary h.1 t with e | e
    · have a := feasible_production_bounds h.1 t
      rw [e,mul_zero] at a
      simp [setup,e,le_antisymm a.2 a.1]
    have hp : 0 < q t := by linarith [h.2.2.2.2 t]
    simp [setup,e,hp.ne']
  exact ⟨h.1.actual,e,e.symm ▸ h.2.1⟩

/-- Keep the production support unchanged. A positive lot clipped to zero
is replaced by at most one unit, and never by more than its initial size. -/
theorem truncate_support (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0)
    (h : uncapacitated d s0 q s) :
    ∃ u v, feasible d (fun _ => (∑ t, d t) + 1) s0 u v (setup q) ∧
      (∀ t, u t ≤ q t) ∧ setup u = setup q := by
  obtain ⟨a,c,hc,le,_⟩ := truncate hd hs h
  rw [show remaining d 0 = ∑ t, d t by simp [remaining]] at hc
  let u := fun t => max (a t) (min (q t) 1)
  have uq (t) : u t ≤ q t := max_le (le t) (min_le_left _ _)
  obtain ⟨v,hv⟩ := increase (u:=u) hc.actual (fun t => le_max_left _ _)
  have uz (t) : u t = 0 ↔ q t = 0 := by
    constructor
    · intro e
      have l := le_max_right (a t) (min (q t) 1)
      change _ ≤ u t at l
      rw [e] at l
      rcases min_le_iff.mp l with a | a
      · exact le_antisymm a (h.2 t).2.1
      · linarith
    intro e
    exact le_antisymm ((uq t).trans e.le) (hv.2 t).2.1
  refine ⟨u,v,feasible_iff.mpr ⟨hv.1,fun t => (hv.2 t).1,?_,
    fun t => (hv.2 t).2.2,?_⟩,uq,?_⟩
  · intro t
    refine ⟨(hv.2 t).2.1,?_⟩
    by_cases e : q t = 0
    · simp [setup,e,(uz t).mpr e]
    rw [setup,if_neg e,mul_one]
    have pos := Finset.sum_nonneg (s:=Finset.univ) (fun t _ => hd t)
    have bnd := (feasible_production_bounds hc t).2
    apply max_le
    · unfold setup at bnd
      split at bnd <;> linarith
    exact (min_le_right _ _).trans (by linarith)
  · intro t; unfold setup; split <;> simp
  funext t
  simp only [setup,uz t]

theorem positive_margin (h : uncapacitated d s0 q s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t, δ + setup q t - 1 ≤ q t := by
  classical
  let r (t) := if q t = 0 then (1:ℝ) else q t
  let S := insert (1:ℝ) (Finset.univ.image r)
  have ne : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨S.min' ne,?_,Finset.min'_le _ _ (Finset.mem_insert_self _ _),?_⟩
  · have hm := Finset.min'_mem S ne
    rcases Finset.mem_insert.mp hm with e|e
    · rw [e]; exact zero_lt_one
    obtain ⟨t,_,et⟩ := Finset.mem_image.mp e
    rw [← et]
    dsimp [r]
    split
    · exact zero_lt_one
    · exact lt_of_le_of_ne (h.2 t).2.1 (Ne.symm (by assumption))
  intro t
  have l := Finset.min'_le S (r t) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r
    (Finset.mem_univ t)))
  by_cases e : q t = 0
  · simp [r,e] at l
    simp [setup,e]; linarith
  simp [setup,r,e] at l ⊢
  exact l

/-- Exact budget decision for arbitrary real costs. If bounded below,
the test is positivity of the objective of a weak-inequality MILP. -/
theorem exercise_2_18_signed (d f p i : Fin n → ℝ) (s0 b : ℝ)
    (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0) :
    withinBudget d f p i s0 b ↔
      (∃ j, marginal p i j < 0) ∨
      ∃ δ q s y, 0 < δ ∧ marginMILP d f p i s0 b δ q s y := by
  constructor
  · rintro ⟨q,s,h,hb⟩
    by_cases bad : ∃ j, marginal p i j < 0
    · exact Or.inl bad
    have hg (t) := le_of_not_gt (show ¬ marginal p i t < 0 from fun lt => bad ⟨t,lt⟩)
    obtain ⟨u,v,hv,le,e⟩ := truncate_support hd hs h
    obtain ⟨δ,pos,l,m⟩ := positive_margin hv.actual
    rw [e] at m
    exact Or.inr ⟨δ,u,v,setup q,pos,hv,
      (cost_mono hv.actual h hg le (fun _ => le_rfl)).trans hb,pos.le,l,m⟩
  rintro (⟨j,hj⟩ | ⟨δ,q,s,y,pos,h⟩)
  · exact unbounded_of_marginal_neg hd hs j hj f b
  exact ⟨q,s,(h.actual pos).1,(h.actual pos).2.2⟩

/-- Upper comparison with the ordinary (weak setup) MILP. Truncating
production does not require cancelling the old setup flags in this direction. -/
theorem lower_comparison (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0)
    (hg : ∀ t, 0 ≤ marginal p i t) (h : withinBudget d f p i s0 b) :
    ∃ r ∈ objectiveValues d f p i (fun _ => ∑ t, d t) s0, r ≤ b := by
  obtain ⟨q,s,h,hb⟩ := h
  obtain ⟨u,v,hv,le,_⟩ := truncate hd hs h
  rw [show remaining d 0 = ∑ t, d t by simp [remaining]] at hv
  have valid : feasible d (fun _ => ∑ t, d t) s0 u v (setup q) := by
    refine feasible_iff.mpr ⟨feasible_initial hv,feasible_balance hv,?_,feasible_inventory_nonneg hv,
      fun t => by unfold setup; split <;> simp⟩
    intro t
    obtain ⟨a,c⟩ := feasible_production_bounds hv t
    refine ⟨a,?_⟩
    by_cases e : q t = 0
    · rw [setup,if_pos e,mul_zero]
      exact (le t).trans e.le
    rw [setup,if_neg e,mul_one]
    have pos := Finset.sum_nonneg (s:=Finset.univ) (fun t _ => hd t)
    unfold setup at c
    split at c <;> linarith
  exact ⟨_,mem_objectiveValues_iff.mpr ⟨u,v,setup q,valid,rfl⟩,
    (cost_mono hv.actual h hg le (fun _ => le_rfl)).trans hb⟩

/-- A weak MILP point need not describe genuine setups. Produce a strictly
positive extra amount on every flagged period to approximate its cost. -/
theorem approximate {M : Fin n → ℝ} {r : ℝ}
    (hr : r ∈ objectiveValues d f p i M s0) (lt : r < b) :
    withinBudget d f p i s0 b := by
  obtain ⟨q,s,y,h,rfl⟩ := mem_objectiveValues_iff.mp hr
  let R := ∑ t, marginal p i t * y t
  obtain ⟨a,pos,cheap⟩ : ∃ a : ℝ, 0 < a ∧ a * R < b - objective f p i q s y := by
    by_cases e : 0 < R
    · obtain ⟨a,ha,l⟩ := exists_between (div_pos (sub_pos.mpr lt) e)
      exact ⟨a,ha,(lt_div_iff₀ e).mp l⟩
    exact ⟨1,zero_lt_one,by linarith [le_of_not_gt e]⟩
  let u := fun t => q t + a * y t
  have le (t) : q t ≤ u t := by
    rcases feasible_setup_binary h t with e|e <;> dsimp [u] <;> rw [e] <;> linarith
  obtain ⟨v,hv⟩ := increase h.actual le
  have ey : setup u = y := by
    funext t
    obtain ⟨lo,hi⟩ := feasible_production_bounds h t
    rcases feasible_setup_binary h t with e|e
    · rw [e,mul_zero] at hi
      simp [setup,u,e,le_antisymm hi lo]
    have pu : 0 < u t := by dsimp [u];rw [e];linarith
    simp [setup,pu.ne',e]
  have eq : objective f p i u v y = objective f p i q s y + a * R := by
    rw [cost_identity hv,cost_identity h.actual,add_assoc]
    unfold R
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply congrArg (remaining i 0 * s0 + ·)
    apply Finset.sum_congr rfl
    intro t _
    dsimp [u]; ring
  refine ⟨u,v,hv,?_⟩
  rw [ey,eq]
  linarith

/-- Single period with positive demand completely covered by initial stock.
At a negative setup charge and a positive unit rate the infimum is excluded. -/
theorem negative_setup (a c : ℝ) (ha : a < 0) (hc : 0 < c) :
    a ∈ objectiveValues (n:=1) (fun _ => 1) (fun _ => a) (fun _ => c)
      (fun _ => 0) (fun _ => 1) 1 ∧
    ∀ b, withinBudget (n:=1) (fun _ => 1) (fun _ => a) (fun _ => c)
      (fun _ => 0) 1 b ↔ a < b := by
  have h : a ∈ objectiveValues (n:=1) (fun _ => 1) (fun _ => a) (fun _ => c)
      (fun _ => 0) (fun _ => 1) 1 := by
    refine mem_objectiveValues_iff.mpr ⟨fun _ => 0,fun k => if k = 0 then 1 else 0,
      fun _ => 1,feasible_iff.mpr ?_,?_⟩
    · simp [Fin.forall_fin_one]
    simp [objective_def]
  refine ⟨h,fun b => ⟨?_,approximate h⟩⟩
  rintro ⟨q,s,hq,l⟩
  simp [objective_def,setup] at l
  by_cases e : q 0 = 0
  · simp [e] at l; linarith
  simp [e] at l
  linarith [mul_pos hc (lt_of_le_of_ne (hq.2 0).2.1 (Ne.symm e))]

private abbrev Plan (n : ℕ) :=
  (Fin n → ℝ) × (Fin (n+1) → ℝ) × (Fin n → ℝ)

private theorem compactPlans (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0) {M : ℝ} (hm : 0 ≤ M) :
    IsCompact {x : Plan n | feasible d (fun _ => M) s0 x.1 x.2.1 x.2.2} := by
  have box := (isCompact_Icc (a:=(0 : Fin n → ℝ)) (b:=fun _ => M)).prod
    ((isCompact_Icc (a:=(0 : Fin (n+1) → ℝ)) (b:=fun k => s0 + k.val * M)).prod
      (isCompact_Icc (a:=(0 : Fin n → ℝ)) (b:=fun _ => (1:ℝ))))
  apply box.of_isClosed_subset
  · simp only [feasible_iff,Set.setOf_and,Set.setOf_forall,Set.setOf_or]
    repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_iInter; intro t
                  | apply isClosed_eq <;> fun_prop | apply isClosed_le <;> fun_prop
  rintro ⟨q,s,y⟩ h
  change feasible d (fun _ => M) s0 q s y at h
  have hy (t) : 0 ≤ y t ∧ y t ≤ 1 := by
    rcases feasible_setup_binary h t with e | e <;> simp [e]
  have hq (t) : q t ≤ M :=
    (feasible_production_bounds h t).2.trans (mul_le_of_le_one_right hm (hy t).2)
  have inv (k : Fin (n+1)) : 0 ≤ s k ∧ s k ≤ s0 + k.val * M := by
    induction k using Fin.induction with
    | zero => simp [feasible_initial h,hs]
    | succ k ih =>
      refine ⟨feasible_inventory_nonneg h k,?_⟩
      rw [feasible_balance h]
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at *
      linarith [hd k,hq k,ih.2]
  exact ⟨⟨fun t => (feasible_production_bounds h t).1,hq⟩,
    ⟨fun k => (inv k).1,fun k => (inv k).2⟩,fun t => (hy t).1,fun t => (hy t).2⟩

private theorem continuousCost (f p i : Fin n → ℝ) :
    Continuous fun x : Plan n => objective f p i x.1 x.2.1 x.2.2 := by
  simp only [objective_def]
  fun_prop

/-- The weak formulation has an attained minimum, even for signed costs. -/
theorem weak_minimum (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0) (f p i : Fin n → ℝ) :
    ∃ r, IsLeast (objectiveValues d f p i (fun _ => ∑ t, d t) s0) r := by
  have c := compactPlans hd hs (Finset.sum_nonneg (s:=Finset.univ) (fun t _ => hd t))
  have ne : {x : Plan n | feasible d (fun _ => ∑ t, d t) s0 x.1 x.2.1 x.2.2}.Nonempty := by
    refine ⟨(d,fun _ => s0,fun _ => 1),feasible_iff.mpr ⟨rfl,fun t => ?_,fun t => ⟨hd t,?_⟩,
      fun _ => hs,fun _ => Or.inr rfl⟩⟩
    · simp
    simpa using Finset.single_le_sum (f:=d) (fun j _ => hd j) (Finset.mem_univ t)
  obtain ⟨x,hx,hmin⟩ := c.exists_isMinOn ne (continuousCost f p i).continuousOn
  refine ⟨_,mem_objectiveValues_iff.mpr ⟨x.1,x.2.1,x.2.2,hx,rfl⟩,?_⟩
  intro r hr
  obtain ⟨q,s,y,h,rfl⟩ := mem_objectiveValues_iff.mp hr
  exact hmin (a:=(q,s,y)) h

/-- At the lower bound supplied by the weak formulation the margin problem
is feasible (possibly with margin zero) and the largest margin is attained. -/
theorem margin_max (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0)
    (hr : b ∈ objectiveValues d f p i (fun _ => ∑ t, d t) s0) :
    ∃ δ, IsGreatest {a | ∃ q s y, marginMILP d f p i s0 b a q s y} δ := by
  let X := {x : Plan n × ℝ | marginMILP d f p i s0 b x.2 x.1.1 x.1.2.1 x.1.2.2}
  have ne : X.Nonempty := by
    obtain ⟨q,s,y,h,rfl⟩ := mem_objectiveValues_iff.mp hr
    have hy (t) : 0 ≤ y t ∧ y t ≤ 1 := by
      rcases feasible_setup_binary h t with e | e <;> simp [e]
    refine ⟨((q,s,y),0),?_,le_rfl,le_rfl,zero_le_one,?_⟩
    · refine feasible_iff.mpr ⟨feasible_initial h,feasible_balance h,?_,
        feasible_inventory_nonneg h,feasible_setup_binary h⟩
      intro t
      obtain ⟨l,u⟩ := feasible_production_bounds h t
      exact ⟨l,u.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (hy t).1)⟩
    intro t
    change 0 + y t - 1 ≤ q t
    linarith [(hy t).2,(feasible_production_bounds h t).1]
  have box := (compactPlans hd hs (add_nonneg (Finset.sum_nonneg
    (s:=Finset.univ) (fun t _ => hd t)) zero_le_one)).prod
      (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have comp : IsCompact X := by
    apply box.of_isClosed_subset
    · dsimp [X,marginMILP]
      simp only [feasible_iff,Set.setOf_and,Set.setOf_forall,Set.setOf_or,objective_def]
      repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_iInter; intro t
                    | apply isClosed_eq <;> fun_prop | apply isClosed_le <;> fun_prop
    exact fun _ h => ⟨h.1,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨x,hx,high⟩ := comp.exists_isMaxOn ne continuous_snd.continuousOn
  refine ⟨x.2,⟨x.1.1,x.1.2.1,x.1.2.2,hx⟩,?_⟩
  rintro a ⟨q,s,y,h⟩
  exact high (a:=((q,s,y),a)) h

/-- The two ordinary weak-inequality MILPs determine the exact endpoint.
The first minimizes cost, the second maximizes the common margin at that
cost. A zero maximum means a finite unattained infimum. -/
theorem signed_minimum (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0)
    (hg : ∀ t, 0 ≤ marginal p i t) (f : Fin n → ℝ) :
    ∃ r δ, IsLeast (objectiveValues d f p i (fun _ => ∑ t, d t) s0) r ∧
      IsGreatest {a | ∃ q s y, marginMILP d f p i s0 r a q s y} δ ∧
      (∀ b, withinBudget d f p i s0 b ↔ r < b ∨ (r = b ∧ 0 < δ)) ∧
      (0 < δ → ∃ q s, uncapacitated d s0 q s ∧ objective f p i q s (setup q) = r) := by
  obtain ⟨r,low⟩ := weak_minimum hd hs f p i
  obtain ⟨δ,high⟩ := margin_max hd hs low.1
  have lb {a} (h : withinBudget d f p i s0 a) : r ≤ a := by
    obtain ⟨_,hr,l⟩ := lower_comparison hd hs hg h
    exact (low.2 hr).trans l
  obtain ⟨q,s,y,h⟩ := high.1
  have exactCost (pos : 0 < δ) : objective f p i q s (setup q) = r :=
    le_antisymm (h.actual pos).2.2 (lb ⟨q,s,h.1.actual,le_rfl⟩)
  refine ⟨r,δ,low,high,fun b => ⟨?_,?_⟩,fun pos => ⟨q,s,h.1.actual,exactCost pos⟩⟩
  · intro hb
    rcases (lb hb).lt_or_eq with l|e
    · exact Or.inl l
    subst b
    rcases (exercise_2_18_signed d f p i s0 r hd hs).mp hb with ⟨j,bad⟩|⟨a,u,v,w,pos,k⟩
    · exact (bad.not_ge (hg j)).elim
    exact Or.inr ⟨rfl,pos.trans_le (high.2 ⟨u,v,w,k⟩)⟩
  rintro (l|⟨rfl,pos⟩)
  · exact approximate low.1 l
  exact ⟨q,s,h.1.actual,(exactCost pos).le⟩

/-- Exact scope of the original total-demand formulation, expressed using
only the data and the two closed MILPs. The right hand side never asks for
an optimizer of the uncapacitated, discontinuous problem. -/
theorem weak_exact_iff (hd : ∀ t, 0 ≤ d t) (hs : 0 ≤ s0) (f p i : Fin n → ℝ) :
    (∀ b, withinBudget d f p i s0 b ↔
      ∃ r ∈ objectiveValues d f p i (fun _ => ∑ t, d t) s0, r ≤ b) ↔
    (∀ t, 0 ≤ marginal p i t) ∧
    ∃ r δ q s y, IsLeast (objectiveValues d f p i (fun _ => ∑ t, d t) s0) r ∧
      0 < δ ∧ marginMILP d f p i s0 r δ q s y := by
  constructor
  · intro eq
    obtain ⟨r,low⟩ := weak_minimum hd hs f p i
    have hg (t) : 0 ≤ marginal p i t := by
      by_contra! bad
      obtain ⟨a,ha,l⟩ := (eq _).mp (unbounded_of_marginal_neg hd hs t bad f (r-1))
      linarith [low.2 ha]
    have h := (eq r).mpr ⟨r,low.1,le_rfl⟩
    rcases (exercise_2_18_signed d f p i s0 r hd hs).mp h with ⟨j,hj⟩|⟨δ,q,s,y,pos,k⟩
    · exact (hj.not_ge (hg j)).elim
    exact ⟨hg,r,δ,q,s,y,low,pos,k⟩
  rintro ⟨hg,r,δ,q,s,y,low,pos,k⟩ b
  refine ⟨lower_comparison hd hs hg,?_⟩
  rintro ⟨a,ha,le⟩
  exact ⟨q,s,k.1.actual,(k.actual pos).2.2.trans ((low.2 ha).trans le)⟩

end LotSizing

end
