/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Certificate
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.BitMachine

/-! A machine-level target for Theorem 8.20. The existence of a single fast
program remains open here. The executable test below applies to one input
and one candidate program. Its independent reference search is outside
the execution whose cost is bounded. -/

namespace CuttingStockProblem.Fast820
open FlatnessBits

variable {m : ℕ} (p : CuttingStockProblem m)

def limit (C c : ℕ) : ℕ :=
  cutting_stock_log_factor p.largestEntry * (C * 2^(c*m))

/-- Each row has a count and m pattern entries. Reading is bounded by the
number of bits supplied. Repeated rows and excess production are allowed. -/
def unpack (out : Bits) := p.readRows out.length out

def Meets (code : Program) (C c : ℕ) : Prop :=
  ∃ out k t, FlatnessBits.run code (BitRun.input p) (limit p C c) = some (out,k) ∧
    unpack p out = some t ∧ (p.tableUsage t).IsOptimal p.demand

/-- One finite machine and two constants must work for all dimensions and data. -/
def Statement : Prop :=
  ∃ (code : Program) (C c : ℕ), ∀ n (q : CuttingStockProblem n), Meets q code C c

def coversRows (t : p.Table) : Bool :=
  (List.finRange m).all (fun i => decide (p.demand i ≤ p.supplied t i))

theorem coversRows_iff (t : p.Table) :
    coversRows p t = true ↔ (p.tableUsage t).Feasible p.demand := by
  rw [cutting_stock_usage.feasible_iff]
  simp only [coversRows, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
  apply forall_congr'
  intro i
  rw [← patternCount_sum_eq_patterns_sum, cutting_stock_usage.patternCount, Finsupp.sum_embDomain]
  change _ ↔ p.demand i ≤ (p.tableUsage t).sum (fun s k => s.val i * k)
  rw [p.table_sum t (fun s => s.val i)]
  rfl

theorem optimal_iff (t : p.Table) :
    (p.tableUsage t).IsOptimal p.demand ↔
      coversRows p t = true ∧ p.countRolls t = p.countRolls p.tableSearch := by
  rw [coversRows_iff, ← table_objective, ← table_objective]
  have ho := p.tableSearch_spec.1
  constructor
  · intro h
    exact ⟨h.1, le_antisymm (h.2 _ ho.1) (ho.2 _ h.1)⟩
  · rintro ⟨hf, he⟩
    exact ⟨hf, fun x hx => he.le.trans (ho.2 x hx)⟩

def assess (code : Program) (C c : ℕ) : Bool :=
  match FlatnessBits.run code (BitRun.input p) (limit p C c) with
  | none => false
  | some (out, _) =>
    match unpack p out with
    | none => false
    | some t => coversRows p t && decide (p.countRolls t = p.countRolls p.tableSearch)

theorem assess_iff (code : Program) (C c : ℕ) :
    assess p code C c = true ↔ Meets p code C c := by
  cases h : FlatnessBits.run code (BitRun.input p) (limit p C c) with
  | none => simp [assess, Meets, h]
  | some pair =>
    obtain ⟨out,k⟩ := pair
    cases ht : unpack p out <;> simp [assess, Meets, h, ht, optimal_iff]

theorem statement_iff :
    Statement ↔ ∃ (code : Program) (C c : ℕ),
      ∀ n (q : CuttingStockProblem n), assess q code C c = true := by
  simp only [Statement, assess_iff]

private theorem exact_steps {code : Program} {s : Config} {fuel k : ℕ} {out : Bits}
    (h : execute code fuel s = some (out,k)) :
    execute code k s = some (out,k) := by
  induction fuel generalizing s k with
  | zero => simp [execute] at h
  | succ fuel ih =>
    cases hi : code[s.pc]? with
    | none => simp [execute, hi] at h
    | some i =>
      cases ha : advance s i with
      | none =>
        simp [execute, hi, ha] at h
        rcases h with ⟨rfl,rfl⟩
        simp [execute, hi, ha]
      | some t =>
        cases he : execute code fuel t with
        | none => simp [execute, hi, ha, he] at h
        | some pair =>
          obtain ⟨bits,j⟩ := pair
          simp [execute, hi, ha, he] at h
          rcases h with ⟨rfl,rfl⟩
          rw [execute]
          simp [hi, ha, ih he]

theorem measured (code : Program) (C c : ℕ) :
    Meets p code C c ↔ ∃ out k t, FlatnessBits.run code (BitRun.input p) k = some (out,k) ∧
      out.length < k ∧ k ≤ limit p C c ∧ unpack p out = some t ∧
      (p.tableUsage t).IsOptimal p.demand := by
  constructor
  · rintro ⟨out,k,t,h,ht,ho⟩
    unfold FlatnessBits.run at h
    have hb := cost_bounds h
    exact ⟨out,k,t,exact_steps h,by simpa using hb.2.2,hb.2.1,ht,ho⟩
  · rintro ⟨out,k,t,h,_,hk,ht,ho⟩
    refine ⟨out,k,t,?_,ht,ho⟩
    unfold FlatnessBits.run at h ⊢
    simpa only [Nat.add_sub_of_le hk] using stable h (limit p C c - k)

/-- Once the whole stream is read, any row allowance at least the number of
decoded rows suffices. No sparsity condition is imposed on machine answers. -/
theorem reread {k : ℕ} {bits : Bits} {t : p.Table}
    (h : p.readRows k bits = some t) {j : ℕ} (hj : t.length ≤ j) :
    p.readRows j bits = some t := by
  induction k generalizing bits t j with
  | zero =>
    cases bits <;> simp [readRows] at h
    cases j <;> simp [readRows, h]
  | succ k ih =>
    cases bits with
    | nil =>
      simp [readRows] at h
      cases j <;> simp [readRows, h]
    | cons b bs =>
      cases hr : Binary.readFields p.fieldBits (m+1) (b::bs) with
      | none => simp [readRows, hr] at h
      | some r =>
        obtain ⟨f,tail⟩ := r
        by_cases hv : p.fits (Fin.tail f) = true
        · cases ht : p.readRows k tail with
          | none => simp [readRows, hr, hv, ht] at h
          | some u =>
            simp [readRows, hr, hv, ht] at h
            subst t
            cases j with
            | zero => simp at hj
            | succ j =>
              have hu := ih ht (j := j) (Nat.le_of_succ_le_succ hj)
              simp [readRows, hr, hv, hu]
        · simp [readRows, hr, hv] at h

theorem unpack_of_decode {out : Bits} {t : p.Table} (h : p.decode out = some t) :
    unpack p out = some t := by
  unfold decode at h
  apply reread p h
  rw [(p.readRows_spec h).2.2]
  exact Nat.le_mul_of_pos_right _ (by unfold fieldBits; positivity)

private def printer (pc : ℕ) : Bits → Program
  | [] => [.halt]
  | b::bs => .emit b (pc+1) :: printer (pc+1) bs

private theorem print_aux (xs bits : Bits) (front : Program) (acc : Bits) :
    execute (front ++ printer front.length bits) (bits.length+1)
      {pc := front.length, left := xs, written := acc} =
      some (acc.reverse ++ bits, bits.length+1) := by
  induction bits generalizing front acc with
  | nil => simp [execute, printer, advance]
  | cons b bs ih =>
    have recStep := ih (front ++ [.emit b (front.length+1)]) (b::acc)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, List.reverse_cons] at recStep
    rw [List.length_cons, execute, printer]
    simp [advance, recStep]

/-- A warning about quantifier order. Allowing the program to depend on the
instance would make the time bound follow from output length alone. -/
theorem pointwise : ∃ code, Meets p code 2 2 := by
  obtain ⟨t,ht,ho,_⟩ := p.solveBinary_spec
  let bits := p.solveBinary.1
  refine ⟨printer 0 bits, (measured p _ _ _).mpr
    ⟨bits,bits.length+1,t,?_,Nat.lt_succ_self _,?_,unpack_of_decode p ht,ho⟩⟩
  · simpa [FlatnessBits.run] using print_aux (BitRun.input p) bits [] []
  · have h : bits.length ≤ cutting_stock_log_factor p.largestEntry * 2^(2*m) := by
      rw [show bits.length = p.solveBinary.2 from (p.encode_size _).2.symm]
      exact p.output_bit_bound.2
    have hp : 0 < cutting_stock_log_factor p.largestEntry * 2^(2*m) := by
      unfold cutting_stock_log_factor
      positivity
    unfold limit
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
    omega

open BitRun.Certificate

/-- Check the machine against one competing table. This requires neither
an optimum as input nor a reference to tableSearch in executable code. -/
def passes (code : Program) (C c : ℕ) (s : Proposal p) : Bool :=
  match FlatnessBits.run code (BitRun.input p) (limit p C c) with
  | none => false
  | some (out, _) =>
    match unpack p out with
    | none => false
    | some t =>
      let r := BitRun.Certificate.run p s
      coversRows p t && (!r.out.1 || decide (p.countRolls t ≤ Binary.value r.out.2))

theorem optimal_against_short (t : p.Table) :
    (p.tableUsage t).IsOptimal p.demand ↔
      ∀ s : Proposal p, s.length ≤ p.rowLimit →
        (coversRows p t && (!(BitRun.Certificate.run p s).out.1 ||
          decide (p.countRolls t ≤ Binary.value (BitRun.Certificate.run p s).out.2))) = true := by
  constructor
  · intro ho s _
    rw [Bool.and_eq_true]
    refine ⟨(coversRows_iff p t).mpr ho.1, ?_⟩
    by_cases h : (BitRun.Certificate.run p s).out.1 = true
    · obtain ⟨u,he,hu⟩ := sound p s h
      have le := ho.2 _ he.feasible
      rw [p.table_objective, hu] at le
      simp [le]
    · simp [h]
  · intro h
    obtain ⟨s,hs,hv,hmin⟩ := complete p
    have hc := (Bool.and_eq_true _ _).mp (h s hs)
    refine ⟨(coversRows_iff p t).mp hc.1, fun y hy => ?_⟩
    rw [p.table_objective]
    exact le_trans (by simpa [hv] using hc.2) (hmin y hy)

/-- Every failure has a short witness. The cost bound concerns the competing
table checker only. A failure to halt within the deadline needs no rows. -/
theorem failure_iff (code : Program) (C c : ℕ) :
    ¬ Meets p code C c ↔ ∃ s : Proposal p, s.length ≤ p.rowLimit ∧
      (BitRun.Certificate.run p s).steps ≤ 128*p.fieldBits^2*2^(3*m) ∧
      passes p code C c s = false := by
  have h : Meets p code C c ↔ ∀ s : Proposal p, s.length ≤ p.rowLimit →
      passes p code C c s = true := by
    cases he : FlatnessBits.run code (BitRun.input p) (limit p C c) with
    | none =>
      simp only [Meets, passes, he]
      exact iff_of_false (by simp) (fun H => by simpa using H [] (Nat.zero_le _))
    | some pair =>
      obtain ⟨out,k⟩ := pair
      cases ht : unpack p out with
      | none =>
        simp only [Meets, passes, he, ht]
        exact iff_of_false (by simp [ht]) (fun H => by simpa using H [] (Nat.zero_le _))
      | some t => simp [Meets, passes, he, ht, optimal_against_short]
  rw [h]
  push Not
  constructor
  · rintro ⟨s,hs,hbad⟩
    exact ⟨s,hs,uniform p s (hs.trans p.rowLimit_parity),by simpa using hbad⟩
  · rintro ⟨s,hs,_,hbad⟩
    exact ⟨s,hs,by simp [hbad]⟩

end CuttingStockProblem.Fast820
