/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Optimum

namespace CuttingStockProblem.Cells820
open FlatnessBits Dense
variable {m : ℕ} (p : CuttingStockProblem m)

def digits := m+p.fieldBits+1
def side (m : ℕ) := maxDim m + 2^m + 2*m + 1
def bitsBound (m L : ℕ) :=
  2 * (2*(side m).size+1) + side m * (side m * (2*(m+L+1)+5)) +
    side m * (2*(m+L+1)+5)

lemma power : 2^m ≤ 2^digits p ∧ p.largestEntry < 2^digits p ∧ goal p < 2^digits p := by
  have h₁ : 2^m ≤ 2^(m+p.fieldBits) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^p.fieldBits ≤ 2^(m+p.fieldBits) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : goal p ≤ 2^(m+p.fieldBits) := by
    rw [goal,List.sum_ofFn,pow_add]
    calc
      _ ≤ ∑ _ : Fin m, 2^p.fieldBits :=
        Finset.sum_le_sum (fun i _ => (p.demand_le i).trans p.field_fits.le)
      _ = m * 2^p.fieldBits := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hp : 0 < 2^(m+p.fieldBits) := by positivity
  have hf := p.field_fits
  unfold digits
  rw [pow_succ]
  omega

lemma small_one : 1 < 2^digits p := by
  unfold digits
  exact Nat.one_lt_two_pow (by omega)

lemma row_bounds {q : Job p} (hq : q ∈ jobs p) {B : ℕ} (hB : B ≤ goal p)
    {r : Row (Col p q)} (hr : r ∈ systemRows p q B) :
    (∀ i, (r.1 i).natAbs < 2^digits p) ∧ r.2.natAbs < 2^digits p := by
  obtain ⟨_,_,hh⟩ := (mem_jobs p _ _).mp hq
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

lemma rational_int {z : ℤ} (hz : z.natAbs < 2^digits p) :
    (rational (z : ℚ)).length ≤ 2*digits p + 5 := by
  have h := Nat.size_le.mpr hz
  simp only [rational,integer,List.length_append,List.length_cons,natural_length,
    Rat.num_intCast,Rat.den_intCast]
  have h1 : Nat.size 1 = 1 := by decide
  omega

lemma list_bits {n : ℕ} (v : Fin n → ℚ) (L : ℕ) (h : ∀ i, (rational (v i)).length ≤ L) :
    (rationals v).length ≤ n * L := by
  rw [rationals,flat_length]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans (by simp)

theorem payload_bound {q : Job p} (hq : q ∈ jobs p) {B : ℕ} (hb : B ≤ goal p) :
    (payload p q B).length ≤ bitsBound m p.fieldBits := by
  let e := number p q
  let rs := systemRows p q B
  let n := dim p q
  let k := n+rs.length
  have hd : dim p q ≤ maxDim m := (job_size p q hq).1
  have hh := ((mem_jobs p _ _).mp hq).2.2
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
    | inr t => exact rational_int p ((row_bounds p hq hb (rs.get_mem t)).1 _)
  have h₂ (i : Fin k) :
      (rational (rhs n rs i)).length ≤ 2*digits p+5 := by
    unfold rhs
    cases finSumFinEquiv.symm i with
    | inl _ => simpa using rational_int p (z := 0) (by simp)
    | inr t => exact rational_int p (row_bounds p hq hb (rs.get_mem t)).2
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

end CuttingStockProblem.Cells820
