/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BitRun

/- A check of a proposed compact table, independent of its source.
   No row has a proof of legality. The local bit operations come from BitRun.
   The checker evaluates a proposal, it does not find a minimizing table. -/
namespace CuttingStockProblem.BitRun.Certificate
open Binary

def capacities (ws : Vec) (W : Word) : Rows → Work Bool
  | [] => pure true
  | (_,v)::r => do
    let z ← dotBits ws v
    let b ← leBits z W true
    let rest ← capacities ws W r
    return b && rest

def check (ws ds : Vec) (W : Word) (r : Rows) : Work (Bool × Word) := do
  let a ← capacities ws W r
  let b ← demandOK r ds
  let c ← total r
  return (a && b,c)

variable {m : ℕ} (p : CuttingStockProblem m)
abbrev Field := Fin (2^p.fieldBits)
abbrev Entry := (Fin m → Field p) × Field p
abbrev Proposal := List (Entry p)
def patternOf (e : Entry p) (i : Fin m) := (e.1 i).val
def usageOf (e : Entry p) := e.2.val
def bitsOf (t : Proposal p) := encodeRows p.fieldBits (usageOf p) (patternOf p) t
def run (t : Proposal p) := check (ws p) (ds p) (stock p) (bitsOf p t)

theorem capacity_iff (t : Proposal p) :
    (capacities (ws p) (stock p) (bitsOf p t)).out = true ↔
      ∀ e ∈ t, patternOf p e ∈ cutting_patterns p.stockWidth p.width := by
  induction t with
  | nil => simp [bitsOf,encodeRows,capacities]
  | cons a t ih =>
    change (capacities _ _ ((_,vector p.fieldBits (patternOf p a)) :: bitsOf p t)).out = _ ↔ _
    rw [capacities,bind_out,bind_out,bind_out,pure_out,Bool.and_eq_true,ih,
      List.forall_mem_cons,← p.fits_iff, fits,decide_eq_true_eq,le_true]
    unfold ws stock
    rw [dot_spec' p.width (patternOf p a) (fun i => (p.width_le_stockWidth i).trans_lt (fieldW p))
      (fun i => (a.1 i).isLt),value_word _ _ (fieldW p)]

theorem accepted (t : Proposal p) :
    (run p t).out.1 = true ↔
      (∀ e ∈ t, patternOf p e ∈ cutting_patterns p.stockWidth p.width) ∧
      ∀ i, (t.map fun e => patternOf p e i * usageOf p e).sum = p.demand i := by
  simp only [run,check,bind_out,pure_out,Bool.and_eq_true,capacity_iff]
  rw [bitsOf,ds,demand_eq _ _ _ _ (fun e _ => e.2.isLt) (fun e i => (e.1 i).isLt) (fieldD p)]

theorem rolls (t : Proposal p) :
    value (run p t).out.2 = (t.map (usageOf p)).sum := by
  change value (total (bitsOf p t)).out = _
  induction t with
  | nil => rfl
  | cons a t ih =>
    change value (total ((word p.fieldBits (usageOf p a),vector p.fieldBits (patternOf p a))
      :: bitsOf p t)).out = _
    rw [total,bind_out,plus_value,ih,value_word _ (usageOf p a) a.2.isLt,List.map_cons,List.sum_cons]
    rfl

/-- A feasible plan read back from every accepted table. Repeated patterns
and zero counts are allowed, since the table semantics adds multiplicities. -/
theorem sound (t : Proposal p) (h : (run p t).out.1 = true) :
    ∃ s : p.Table, ExactDemand p.demand (p.tableUsage s) ∧
      (p.tableUsage s).objective = value (run p t).out.2 := by
  obtain ⟨ha,hb⟩ := (accepted p t).mp h
  let s : p.Table := t.attach.map fun e => (⟨patternOf p e.val,ha _ e.property⟩,usageOf p e.val)
  refine ⟨s,(p.table_exact s).mpr ?_,?_⟩
  · intro i
    unfold supplied s
    rw [List.map_map]
    exact (congrArg List.sum (List.attach_map_val (l := t)
      (f := fun e => patternOf p e i * usageOf p e))).trans (hb i)
  · rw [p.table_objective,rolls]
    simp [countRolls,s,Function.comp_def]

/-- There is an accepted short table attaining the unrestricted minimum,
even if competitors are allowed to overproduce. -/
theorem complete :
    ∃ t : Proposal p, t.length ≤ p.rowLimit ∧ (run p t).out.1 = true ∧
      ∀ y : cutting_stock_usage p.width p.stockWidth, y.Feasible p.demand →
        value (run p t).out.2 ≤ y.objective := by
  obtain ⟨ho,he,hk,_,hc⟩ := p.tableSearch_spec
  let t : Proposal p := p.tableSearch.attach.map fun e =>
    (fun i => ⟨e.val.1.val i,(p.roll_le _ _).trans_lt p.field_fits⟩,
      ⟨e.val.2,(hc _ e.property).2.trans_lt p.field_fits⟩)
  refine ⟨t,by simpa [t],(accepted p t).mpr ⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact e.val.1.property
  · intro i
    unfold t
    rw [List.map_map]
    exact (congrArg List.sum (List.attach_map_val (l := p.tableSearch)
      (f := fun e => e.1.val i * e.2))).trans ((p.table_exact _).mp he i)
  · intro y hy
    have h := ho.2 y hy
    rw [p.table_objective] at h
    rw [rolls]
    unfold t
    rw [List.map_map]
    exact (congrArg List.sum (List.attach_map_val (l := p.tableSearch)
      (f := Prod.snd))).trans_le h

theorem budget_iff (b : ℕ) :
    (∃ y : cutting_stock_usage p.width p.stockWidth, y.Feasible p.demand ∧ y.objective ≤ b) ↔
    ∃ t : Proposal p, t.length ≤ p.rowLimit ∧ (run p t).out.1 = true ∧
      value (run p t).out.2 ≤ b := by
  constructor
  · rintro ⟨y,hy,hb⟩
    obtain ⟨t,hl,hv,ho⟩ := complete p
    exact ⟨t,hl,hv,(ho y hy).trans hb⟩
  · rintro ⟨t,_,hv,hb⟩
    obtain ⟨s,he,ho⟩ := sound p t hv
    exact ⟨_,he.feasible,ho.trans_le hb⟩

def capCost (L n : ℕ) := dotBound L n + 2*(3*L+n)+7

theorem capacity_cost (t : Proposal p) :
    (capacities (ws p) (stock p) (bitsOf p t)).steps ≤
       1+t.length*capCost p.fieldBits m := by
  induction t with
  | nil => simp [bitsOf,encodeRows,capacities]
  | cons a t ih =>
    have hx : (ws p).length = m := List.length_ofFn
    have hw : (stock p).length = p.fieldBits := word_length _ _
    obtain ⟨hl,ht⟩ := dot_le (show Fits p.fieldBits (ws p) from vector_fits _ _)
      (vector_fits p.fieldBits (patternOf p a))
    rw [hx] at hl ht
    change (capacities _ _ ((word p.fieldBits (usageOf p a),
        vector p.fieldBits (patternOf p a)) :: bitsOf p t)).steps ≤ _
    rw [capacities,bind_steps,bind_steps,bind_steps,pure_steps,le_steps,hw,
      List.length_cons,Nat.succ_mul t.length]
    unfold capCost at *
    omega

def bound (L n k : ℕ) :=
  (1+k*capCost L n) + (1+n*demandCost L k) + (1+k*(2*(L+k)+2)) + 4

theorem steps (t : Proposal p) :
    (run p t).steps ≤ bound p.fieldBits m t.length := by
  have hs : Shape p.fieldBits m (bitsOf p t) := by
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨(word_length _ _).le,vector_fits _ _,List.length_ofFn.le⟩
  have hk : (bitsOf p t).length = t.length := List.length_map _
  have hd := demand_le hs (show Fits p.fieldBits (ds p) from vector_fits _ _) hk.le
  rw [show (ds p).length = m from List.length_ofFn] at hd
  have ht := (total_le hs).2
  rw [hk] at ht
  have ha := capacity_cost p t
  simp only [run,check,bind_steps,pure_steps,bound]
  omega

lemma majorant {L n k K : ℕ} (hL : 1 ≤ L) (hn : n ≤ K) (hk : k ≤ K) (hK : 1 ≤ K) :
    bound L n k ≤ 128 * L^2 * K^3 := by
  calc
    bound L n k ≤ bound L K K := by
      unfold bound capCost demandCost dotBound multBound
      gcongr
    _ ≤ _ := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hL
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hK
      unfold bound capCost demandCost dotBound multBound
      zify
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- All candidates, including rejected ones, on fixed-width bit fields.
The cost does not include generating the candidate or searching for it. -/
theorem uniform (t : Proposal p) (h : t.length ≤ 2^m) :
    (run p t).steps ≤ 128*p.fieldBits^2*2^(3*m) := by
  rw [Nat.mul_comm 3 m,pow_mul]
  exact (steps p t).trans (majorant (Nat.succ_pos _) (Nat.lt_two_pow_self : m < 2^m).le h
    (Nat.two_pow_pos _))

end CuttingStockProblem.BitRun.Certificate
