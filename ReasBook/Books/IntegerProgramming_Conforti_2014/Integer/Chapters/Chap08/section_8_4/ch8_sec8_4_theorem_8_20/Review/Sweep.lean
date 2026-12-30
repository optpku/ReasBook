/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Review.Endpoints

/-! A full unsuccessful scan is unavoidable for the current binary search
with any positive order. This concerns only the implementation of solve. -/
namespace CuttingStockProblem.Cells820.Review
variable {m : ℕ} (p : CuttingStockProblem m) (e : Bank m)

private theorem sweep_aux (ok : Certified e) (hn : ¬ Possible p 0)
    (n hi : ℕ) (hb : hi ≤ goal p) (lt : hi < 2^n)
    {t : p.Table} {s : Stats} (h : bisect p e n 0 hi = some (t,s)) :
    (jobs p).length ≤ s.calls := by
  induction n generalizing hi t s with
  | zero =>
    rw [pow_zero] at lt
    have : hi = 0 := by omega
    subst hi
    obtain ⟨r,hr,_⟩ := all_calls p e ok 0 hn
    simp [bisect,hr] at h
  | succ n ih =>
    let mid := (0+hi)/2
    have hm : mid ≤ goal p := by unfold mid; omega
    obtain ⟨a,r,hr,_,ha⟩ := decision p e ok hm
    rw [bisect] at h
    change tryJobs p e ((0+hi)/2) (jobs p) = some (a,r) at hr
    rw [hr] at h
    cases a with
    | none =>
      obtain ⟨v,hv,eq⟩ := all_calls p e ok mid ha
      rw [hr] at hv
      have er : r = v := (Prod.mk.inj (Option.some.inj hv)).2
      cases hx : bisect p e n (mid+1) hi with
      | none => simp only [mid,Nat.zero_add] at hx; simp [hx] at h
      | some u =>
        obtain ⟨w,d⟩ := u
        simp only [mid,Nat.zero_add] at hx
        simp [hx] at h
        obtain ⟨_,rfl⟩ := h
        rw [er,Stats.plus,eq]
        exact Nat.le_add_right _ _
    | some a =>
      cases hx : bisect p e n 0 mid with
      | none => simp only [mid,Nat.zero_add] at hx; simp [hx] at h
      | some u =>
        obtain ⟨w,d⟩ := u
        rw [pow_succ] at lt
        have le := ih mid hm (by unfold mid; omega) hx
        simp only [mid,Nat.zero_add] at hx
        simp [hx] at h
        obtain ⟨_,rfl⟩ := h
        exact le.trans (Nat.le_add_left _ _)

theorem full_sweep (ok : Certified e) (i : Fin m) (pos : 0 < p.demand i) :
    ∃ t s, solve p e = some (t,s) ∧ (jobs p).length ≤ s.calls ∧
      s.calls ≤ s.instructions ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨t,s,h,w,_,opt⟩ := solve_spec p e ok
  exact ⟨t,s,h,sweep_aux p e ok (no_zero p i pos) _ _ le_rfl Nat.lt_log2_self h,w.2.1,opt⟩

/-- Each nonempty item set has at least two labels. The all-zero pattern
cannot share its label with a roll containing even one item. -/
theorem two_columns (i : Fin m) : 2 ≤ (anchors p).card := by
  let z : p.Roll := ⟨fun _ => 0,by simp [mem_cutting_patterns_iff]⟩
  let u : p.Roll := ⟨fun j => if i = j then 1 else 0,by
    rw [mem_cutting_patterns_iff]
    simpa [mul_ite] using p.width_le_stockWidth i⟩
  obtain ⟨a,ha,ea⟩ := represented p z
  obtain ⟨b,hb,eb⟩ := represented p u
  have ne : a ≠ b := by
    intro eq
    have h := ea.symm.trans ((congrArg (label p) eq).trans eb)
    have h' := (reflect (d:=m+2) (x:=vec p z (some i)) (y:=vec p u (some i))
      (by omega) (congrFun h (some i))).1
    simp [vec,u,z] at h'
  exact Finset.one_lt_card.mpr ⟨a,ha,b,hb,ne⟩

theorem jobs_floor (i : Fin m) : 2^((m+2)*2^m) ≤ (jobs p).length :=
  (Nat.pow_le_pow_left (two_columns p i) _).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (jobs_lower p))

/-- Distinct widths, all demands positive, and unbounded item dimension. -/
def growing (m : ℕ) : CuttingStockProblem m :=
  ⟨fun i => i.val+1,m+1,fun _ => 1,fun _ => Nat.succ_pos _,fun i =>
    Nat.succ_le_succ i.isLt.le⟩

theorem growing_limit (C c : ℕ) (hc : c+2 ≤ m) (hC : C ≤ m) :
    Fast820.limit (growing m) C c < 2^((m+2)*2^m) := by
  have hp : m < 2^m := Nat.lt_two_pow_self
  have ha : (growing m).largestEntry ≤ m+1 := by
    apply max_le le_rfl
    exact max_le (Finset.sup_le (fun i _ => (growing m).width_le_stockWidth i))
      (Finset.sup_le (fun _ _ => Nat.succ_le_succ (Nat.zero_le _)))
  have log : cutting_stock_log_factor (growing m).largestEntry ≤ 2^m := by
    have l : (growing m).largestEntry + 1 ≤ 2^m := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
      have h : k < 2^k := Nat.lt_two_pow_self
      rw [hk] at ha ⊢
      rw [pow_add,pow_one]
      omega
    exact (Nat.succ_le_succ (log_le l)).trans hp
  have h : 2^m * (2^m * 2^(c*m)) < 2^((m+2)*2^m) := by
    rw [← pow_add,← pow_add]
    apply Nat.pow_lt_pow_right Nat.one_lt_two
    nlinarith [Nat.mul_le_mul_right m (hc.trans hp.le)]
  exact lt_of_le_of_lt (Nat.mul_le_mul log
    (Nat.mul_le_mul_right _ (hC.trans hp.le))) h

theorem growing_exceeds (C c : ℕ) (hc : c+2 ≤ m) (hC : C ≤ m) (ok : Certified e) :
    ∃ t s, solve (growing m) e = some (t,s) ∧
      Fast820.limit (growing m) C c < s.calls ∧ s.calls ≤ s.instructions ∧
      ((growing m).tableUsage t).IsOptimal (growing m).demand := by
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨t,s,h,le,hcost,ho⟩ := full_sweep (growing m) e ok i Nat.one_pos
  exact ⟨t,s,h,(growing_limit C c hc hC).trans_le ((jobs_floor _ i).trans le),hcost,ho⟩

end CuttingStockProblem.Cells820.Review
