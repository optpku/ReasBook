/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Reach

namespace CuttingStockProblem.Cells820.Writeback
open Binary
variable {m : ℕ} (p : CuttingStockProblem m)

/-- Unlike decode, Fast820.unpack uses a row allowance derived from the
stream. Zero counts and repeated patterns are retained in their original order. -/
theorem read_at (t : p.Table) (hc : ∀ e ∈ t, e.2 < 2 ^ p.fieldBits)
    (k : ℕ) (hk : t.length ≤ k) : p.readRows k (p.encode t).1 = some t := by
  unfold encode
  induction t generalizing k with
  | nil => cases k <;> rfl
  | cons e t ih =>
    cases k with
    | zero => simp at hk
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
        · exact hc e (List.mem_cons_self ..)
        · exact (p.roll_le e.1 j).trans_lt p.field_fits
      have hf := (p.fits_iff _).mpr e.1.property
      have hr := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)) k
        (Nat.le_of_succ_le_succ hk)
      rw [read_rows_cons _ _ _ hne,putRows,read_put_fields _ _ _ _ he]
      simp [rowFields,hf,hr]

theorem unpack_iff (t : p.Table) :
    Fast820.unpack p (p.encode t).1 = some t ↔ ∀ e ∈ t, e.2 < 2 ^ p.fieldBits := by
  constructor
  · exact fun h => (p.readRows_spec h).2.1
  intro hc
  apply read_at p t hc
  rw [(p.encode_size t).1]
  exact Nat.le_mul_of_pos_right _ (by unfold fieldBits; positivity)

theorem unpack_counts (t : p.Table) (hc : ∀ e ∈ t, e.2 ≤ p.largestEntry) :
    Fast820.unpack p (p.encode t).1 = some t :=
  (unpack_iff p t).mpr fun e he => (hc e he).trans_lt p.field_fits

theorem unpack_optimal {t : p.Table} (ho : (p.tableUsage t).IsOptimal p.demand) :
    Fast820.unpack p (p.encode t).1 = some t :=
  unpack_counts p _ (counts p ho)

lemma width_le : p.fieldBits ≤ cutting_stock_log_factor p.largestEntry := by
  unfold fieldBits cutting_stock_log_factor
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _))

lemma volume {t : p.Table} (ht : t.length ≤ bound m) :
    (p.encode t).1.length ≤ p.fieldBits * (3 * 2^(3*m)) := by
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have h : m+3 ≤ 3*2^m := by omega
  rw [(p.encode_size t).1]
  calc
    _ ≤ (3*2^m)*2^m * (2^m*p.fieldBits) :=
      Nat.mul_le_mul (ht.trans (Nat.mul_le_mul_right _ h)) (Nat.mul_le_mul_right _ hm)
    _ = _ := by rw [show 3*m = m+m+m by omega,pow_add,pow_add]; ring

theorem output_length {t : p.Table} (ht : t.length ≤ bound m) :
    (p.encode t).1.length ≤ Fast820.limit p 3 3 :=
  (volume p ht).trans (Nat.mul_le_mul_right _ (width_le p))

/-- These are the actual local bit-list transitions of BitRun.write,
starting with the binary rows of t, not a row-count surrogate. -/
def emit (t : p.Table) := BitRun.write (BitRun.rows p t)

theorem emit_exact (t : p.Table) :
    (emit p t).out = (p.encode t).1 ∧
    (emit p t).steps = 1 + t.length * (2 + 2*(m+1) + 2*((m+1)*p.fieldBits)) :=
  ⟨BitRun.write_eq p t,BitRun.write_steps p t⟩

theorem emit_linear (t : p.Table) :
    (emit p t).steps ≤ 1 + 6*(p.encode t).1.length := by
  have hl : 1 ≤ p.fieldBits := Nat.succ_pos _
  have h : 2 + 2*(m+1) + 2*((m+1)*p.fieldBits) ≤ 6*((m+1)*p.fieldBits) := by
    nlinarith [Nat.mul_le_mul_left m hl]
  rw [(emit_exact p t).2,(p.encode_size t).1]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ h).trans_eq (by ring)) _

theorem emit_bound {t : p.Table} (ht : t.length ≤ bound m) :
    (emit p t).steps ≤ Fast820.limit p 19 3 := by
  have h : 1 ≤ p.fieldBits * 2^(3*m) := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  refine (emit_linear p t).trans (le_trans ?_ (Nat.mul_le_mul_right (19*2^(3*m)) (width_le p)))
  nlinarith [volume p ht]

structure Written (t : p.Table) (bits : List Bool) (steps : ℕ) : Prop where
  stream : bits = (p.encode t).1
  unpack : Fast820.unpack p bits = some t
  size : bits.length = t.length * ((m+1)*p.fieldBits)
  size_le : bits.length ≤ Fast820.limit p 3 3
  step_le : steps ≤ Fast820.limit p 19 3

theorem written {t : p.Table} (ho : (p.tableUsage t).IsOptimal p.demand)
    (ht : t.length ≤ bound m) : Written p t (emit p t).out (emit p t).steps := by
  rw [(emit_exact p t).1]
  exact ⟨rfl,unpack_optimal p ho,(p.encode_size t).1,output_length p ht,emit_bound p ht⟩

end CuttingStockProblem.Cells820.Writeback
