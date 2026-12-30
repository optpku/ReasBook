/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Serialize

namespace CuttingStockProblem.Cells820.Packing
open FlatnessBits Dense
variable {m : ℕ} (p : CuttingStockProblem m)

/-- The old list membership proof is only needed for two numerical
inequalities. State these explicitly for any new representative list. -/
structure Fits (q : Job p) : Prop where
  vars : dim p q ≤ maxDim m
  extra : q.2 ≤ 2^m

lemma fits_old {q : Job p} (hq : q ∈ jobs p) : Fits p q :=
  ⟨(job_size p q hq).1,((mem_jobs p _ _).mp hq).2.2⟩

lemma Fits.rows {q : Job p} (h : Fits p q) (B : ℕ) : height p q B ≤ side m := by
  unfold height side
  rw [system_length]
  have := h.vars
  have := h.extra
  omega

lemma Fits.cols {q : Job p} (h : Fits p q) : dim p q ≤ side m :=
  h.vars.trans (by unfold side; have := Nat.zero_le (2^m:ℕ); omega)

lemma Fits.plan {q : Job p} (h : Fits p q) : q.1.length ≤ side m :=
  (Nat.le_add_right ..).trans (h.cols p)

lemma Fits.slots {q : Job p} (h : Fits p q) : q.2 ≤ side m :=
  h.extra.trans (by unfold side; have := Nat.zero_le (2^m:ℕ); omega)

lemma Fits.small {q : Job p} (h : Fits p q) : q.2 < 2^digits p :=
  h.extra.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by unfold digits; omega))

lemma items (m : ℕ) : m ≤ side m := by unfold side; have := Nat.zero_le (2^m:ℕ); omega

lemma field_bounds {q : Job p} (hq : Fits p q) {B : ℕ} (hB : B ≤ goal p)
    {r : Row (Col p q)} (hr : r ∈ systemRows p q B) :
    (∀ i, (r.1 i).natAbs < 2^digits p) ∧ r.2.natAbs < 2^digits p := by
  have hh := hq.extra
  obtain ⟨hm,ha,hg⟩ := power p
  have h1 := small_one p
  have hw (i : Fin m) : p.width i < 2^digits p :=
    (p.width_le_stockWidth i).trans_lt ((le_max_left _ _).trans_lt ha)
  have he (i : Fin m) : p.demand i < 2^digits p := (p.demand_le i).trans_lt ha
  have hc (i : Fin m) (j : Col p q) : (production p q i j).natAbs < 2^digits p := by
    cases j with
    | inl k => exact (p.roll_le _ i).trans_lt ha
    | inr k =>
      obtain ⟨a,b⟩ := k
      change (if b = i then (1 : ℤ) else 0).natAbs < _
      split <;> simp [h1]
  simp only [systemRows,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and,
    both,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (⟨j,rfl⟩|⟨i,h|h⟩)|rfl
  · refine ⟨?_,(le_max_left _ _).trans_lt ha⟩
    rintro (a | ⟨a,i⟩)
    · simp [widthRow]
    · simp only [widthRow]; split
      · exact hw i
      · simp
  · subst r; exact ⟨hc i,he i⟩
  · subst r; simpa only [Int.natAbs_neg,Int.natAbs_natCast] using And.intro (hc i) (he i)
  · refine ⟨?_,?_⟩
    · rintro (j|j) <;> simp [cost,h1]
    · change ((B : ℤ) - q.2).natAbs < 2^digits p
      have hm' : 2^m < 2^digits p := by
        apply Nat.pow_lt_pow_right Nat.one_lt_two
        unfold digits; omega
      omega

theorem length_bound {q : Job p} (hq : Fits p q) {B : ℕ} (hb : B ≤ goal p) :
    (payload p q B).length ≤ bitsBound m p.fieldBits := by
  let e := number p q
  let rs := systemRows p q B
  let n := dim p q
  let k := n+rs.length
  have hd : dim p q ≤ maxDim m := hq.vars
  have hh := hq.extra
  have hk : k ≤ side m := by
    unfold k n rs side
    rw [system_length]
    omega
  have hn : n ≤ side m := (Nat.le_add_right _ rs.length).trans hk
  have h₁ (i : Fin k) (j : Fin n) :
      (rational (mat e rs i j)).length ≤ 2*digits p+5 := by
    simp only [mat,Matrix.of_apply,A]
    cases finSumFinEquiv.symm i with
    | inl t =>
      change (rational (if j = t then -1 else 0)).length ≤ _
      split
      · simpa using rational_int p (z := -1) (by simpa using small_one p)
      · simpa using rational_int p (z := 0) (by simp)
    | inr t => exact rational_int p ((field_bounds p hq hb (rs.get_mem t)).1 _)
  have h₂ (i : Fin k) :
      (rational (rhs n rs i)).length ≤ 2*digits p+5 := by
    unfold rhs
    cases finSumFinEquiv.symm i with
    | inl _ => simpa using rational_int p (z := 0) (by simp)
    | inr t => exact rational_int p (field_bounds p hq hb (rs.get_mem t)).2
  change (system (mat e rs) (rhs n rs)).length ≤ _
  simp only [system,List.length_append,natural_length,flat_length]
  have hr : (∑ i, (rationals ((mat e rs) i)).length) ≤
      side m * (side m * (2*digits p+5)) := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => list_bits _ _ (h₁ i)))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hn)
  refine Nat.add_le_add (Nat.add_le_add ?_ hr)
    ((list_bits _ _ h₂).trans (Nat.mul_le_mul_right _ hk))
  have ha := Nat.size_le_size hk
  have hbb := Nat.size_le_size hn
  change 2*k.size+1+(2*n.size+1) ≤ _
  omega

end CuttingStockProblem.Cells820.Packing
