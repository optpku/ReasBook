/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.NormalForm

/-! A finite family of linear integer feasibility problems. Only the fixed
pattern columns and the number of residual rolls are enumerated. -/
namespace CuttingStockProblem.Cells820
variable {m : ℕ} (p : CuttingStockProblem m)

abbrev Job := p.Plan × ℕ
def columns :=
  (p.rolls.filter (fun s => decide
    (p.rolls.find? (fun t => decide (label p t = label p s)) = some s))).dedup

@[simp] theorem mem_columns (s : p.Roll) : s ∈ columns p ↔ s ∈ anchors p := by
  simp [columns,anchors,p.mem_rolls]

@[simp] theorem length_columns : (columns p).length = (anchors p).card := by
  have h : (columns p).toFinset = anchors p := by ext; simp
  rw [← h,columns,List.toFinset_card_of_nodup (List.nodup_dedup _)]

def jobs : List (Job p) :=
  (plans (columns p) ((m+2)*2^m)).flatMap fun a =>
    (List.range (2^m+1)).map (fun h => (a,h))

private lemma plans_iff {α : Type} (l t : List α) (k : ℕ) :
    t ∈ plans l k ↔ t.length ≤ k ∧ ∀ e ∈ t, e ∈ l := by
  induction k generalizing t with
  | zero => cases t <;> simp [plans]
  | succ k ih =>
    cases t with
    | nil => simp [plans]
    | cons x t => simp [plans,ih]; tauto

theorem mem_jobs (a : p.Plan) (h : ℕ) :
    (a,h) ∈ jobs p ↔
      a.length ≤ (m+2)*2^m ∧ (∀ s ∈ a, s ∈ anchors p) ∧ h ≤ 2^m := by
  simp [jobs,plans_iff,and_assoc]

theorem job_size (q : Job p) (hq : q ∈ jobs p) :
    q.1.length + q.2*m ≤ (2*m+2)*2^m ∧ q.2+m+1 ≤ 2^m+m+1 := by
  obtain ⟨hl,_,hh⟩ := (mem_jobs p _ _).mp hq
  refine ⟨(Nat.add_le_add hl (Nat.mul_le_mul_right _ hh)).trans_eq ?_,by omega⟩
  ring

theorem job_count :
    (jobs p).length ≤
      ((((p.fieldBits+1) * (2*(m+2)) * ((p.fieldBits+1) * (p.fieldBits+1)))^(m+1)
        + 1)^((m+2)*2^m)) * (2^m+1) := by
  have h (r k : ℕ) : testCount r k ≤ (r+1)^k := by
    induction k with
    | zero => simp [testCount]
    | succ k ih =>
      rw [testCount,pow_succ,Nat.mul_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.one_le_pow _ _ (by omega))
  have he : (jobs p).length = testCount (anchors p).card ((m+2)*2^m) * (2^m+1) := by
    simp [jobs,List.length_flatMap,List.map_const',List.sum_replicate,plans_length]
  rw [he]
  exact Nat.mul_le_mul_right _ ((h _ _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (anchors_card p) 1) _))

abbrev Counts (q : Job p) := Fin q.1.length → ℕ
abbrev Extras (q : Job p) := Fin q.2 → Fin m → ℕ

/-- The unknowns are the counts b and the individual entries z. -/
def Rows (q : Job p) (B : ℕ) (b : Counts p q) (z : Extras p q) : Prop :=
  (∀ j, ∑ i, p.width i * z j i ≤ p.stockWidth) ∧
  (∀ i, (∑ j, (q.1.get j).val i * b j) + (∑ j, z j i) = p.demand i) ∧
  (∑ j, b j) + q.2 ≤ B

instance (q : Job p) (B : ℕ) (b : Counts p q) (z : Extras p q) :
    Decidable (Rows p q B b z) := by unfold Rows; infer_instance

def recover (q : Job p) (b : Counts p q) (z : Extras p q)
    (h : ∀ j, ∑ i, p.width i * z j i ≤ p.stockWidth) : p.Table :=
  join p (List.ofFn (fun j => (q.1.get j,b j)))
    (List.ofFn (fun j => ⟨z j,(mem_cutting_patterns_iff _ _ _).mpr (h j)⟩))

theorem recover_spec (q : Job p) (B : ℕ) (b : Counts p q) (z : Extras p q)
    (h : Rows p q B b z) :
    ExactDemand p.demand (p.tableUsage (recover p q b z h.1)) ∧
    (p.tableUsage (recover p q b z h.1)).objective ≤ B := by
  rw [p.table_exact,p.table_objective]
  unfold recover
  constructor
  · intro i
    rw [supply_join]
    simpa [supplied,List.map_ofFn,Function.comp_def,List.sum_ofFn] using h.2.1 i
  · rw [cost_join]
    simpa [countRolls,List.map_ofFn,Function.comp_def,List.sum_ofFn] using h.2.2

theorem compile_table (t : p.Table) (u : p.Plan) (B : ℕ)
    (he : ExactDemand p.demand (p.tableUsage (join p t u)))
    (hb : (p.tableUsage (join p t u)).objective ≤ B) :
    ∃ b z, Rows p (t.map Prod.fst,u.length) B b z := by
  refine ⟨fun j => (t.get (j.cast (List.length_map _))).2,
    fun j => (u.get j).val, fun j => (mem_cutting_patterns_iff _ _ _).mp (u.get j).property,
    ?_, ?_⟩
  · intro i
    have hs := (p.table_exact _).mp he i
    rw [supply_join] at hs
    unfold supplied at hs
    rw [← List.ofFn_get t, ← List.ofFn_get u, List.map_ofFn, List.map_ofFn,
      List.sum_ofFn, List.sum_ofFn] at hs
    refine Eq.trans (congrArg (· + ∑ j, (u.get j).val i) ?_) hs
    refine Eq.trans ?_ (Equiv.sum_comp (finCongr (List.length_map (as := t) Prod.fst))
      (fun j => (t.get j).1.val i * (t.get j).2))
    apply Finset.sum_congr rfl
    intro j _
    simp
  · rw [table_objective,cost_join] at hb
    unfold countRolls at hb
    rw [← List.ofFn_get t, List.map_ofFn, List.sum_ofFn] at hb
    have eq := Equiv.sum_comp (finCongr (List.length_map (as := t) Prod.fst))
      (fun j => (t.get j).2)
    exact (Nat.add_le_add_right eq.le _).trans hb

theorem budget_iff (B : ℕ) :
    (∃ y : cutting_stock_usage p.width p.stockWidth, y.Feasible p.demand ∧ y.objective ≤ B) ↔
    ∃ q ∈ jobs p, ∃ b z, Rows p q B b z := by
  constructor
  · rintro ⟨y,hy,hb⟩
    obtain ⟨t,u,ht,hu,ha,he,ho⟩ := optimal_form p
    refine ⟨(t.map Prod.fst,u.length),(mem_jobs p _ _).mpr
      ⟨by simpa using ht,?_,hu⟩,compile_table p t u B he ((ho.2 y hy).trans hb)⟩
    intro s hs
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hs
    exact ha e hem
  · rintro ⟨q,_,b,z,h⟩
    obtain ⟨he,hb⟩ := recover_spec p q B b z h
    exact ⟨_,he.feasible,hb⟩

end CuttingStockProblem.Cells820
