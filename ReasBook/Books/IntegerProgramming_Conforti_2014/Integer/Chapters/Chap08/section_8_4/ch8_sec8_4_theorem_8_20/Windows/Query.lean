/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Labels

namespace CuttingStockProblem.Cells820.Windows
open Dense FlatnessBits
variable {m : ℕ} (p : CuttingStockProblem m) (a : Window p)

def parse : Bits → Option (Option p.Roll)
  | [true] => some none
  | false :: xs => do
    let (z,[]) ← LegacyPolytope.readVector (m+1) xs | none
    let s ← back p a z
    return some s
  | _ => none

/-- The outer none is an execution or parse failure. Only some (none, ...)
represents an empty label. Record both wire lengths and the actual number
of instructions returned by the interpreter. -/
structure Bill where
  calls : ℕ
  sent : ℕ
  received : ℕ
  instructions : ℕ
  deriving Repr

def Bill.plus (u v : Bill) : Bill :=
  ⟨u.calls+v.calls,u.sent+v.sent,u.received+v.received,u.instructions+v.instructions⟩

def query (e : Kernel) : Option (Option p.Roll × Bill) := do
  let req := payload p a
  let (out,k) ← FlatnessBits.run e.code req (e.fuel req.length)
  let ans ← parse p a out
  return (ans,⟨1,req.length,out.length,k⟩)

def Answer : Option p.Roll → Prop
  | some s => label p s = target p a
  | none => ¬ ∃ s : p.Roll, label p s = target p a

set_option maxHeartbeats 600000 in
theorem query_spec (e : Kernel) (he : e.certified (m+1)) :
    ∃ s b, query p a e = some (s,b) ∧ Answer p a s ∧
      b.calls = 1 ∧ b.sent = (payload p a).length ∧
      b.received < b.instructions ∧ b.instructions ≤ e.fuel b.sent := by
  obtain ⟨u,hc,he,hf⟩ := he
  rcases hc (mat (finSuccEquiv m).symm (rows p a)) (rhs (m+1) (rows p a)) with
    ⟨z,hz⟩|⟨hn,hh⟩
  · obtain ⟨k,hk,hl,hb⟩ := Solver.measured hz
    obtain ⟨s,hs,ha⟩ := read_solution p a z.val z.property
    have hread : LegacyPolytope.readVector (m+1) (vector z.val) = some (z.val,[]) :=
      by simpa using LegacyPolytope.readVector_vector z.val []
    refine ⟨some s,⟨1,(payload p a).length,(false::vector z.val).length,k⟩,
      ?_,ha,rfl,rfl,hl,?_⟩
    · simp [query,payload,he,hf,hk,parse,hread,hs]
    · change k ≤ e.fuel (payload p a).length
      rw [hf]; exact hb
  · obtain ⟨k,hk,hl,hb⟩ := Solver.measured hh
    refine ⟨none,⟨1,(payload p a).length,[true].length,k⟩,
      ?_,mt (feasible_iff p a).mpr hn,rfl,rfl,hl,?_⟩
    · simp [query,payload,he,hf,hk,parse]
    · change k ≤ e.fuel (payload p a).length
      rw [hf]; exact hb

/-- The end points have already been clipped. Even deliberately empty
intervals require at most W+1 on the right hand side. -/
lemma row_bound {r : Row (Axis m)} (h : r ∈ rows p a) :
    (∀ i, (r.1 i).natAbs < 2^digits p) ∧ r.2.natAbs < 2^digits p := by
  have hw : p.stockWidth < 2^p.fieldBits := (le_max_left _ _).trans_lt p.field_fits
  have hb : 2^p.fieldBits < 2^digits p :=
    Nat.pow_lt_pow_right Nat.one_lt_two (by unfold digits; omega)
  have he : p.stockWidth + 1 < 2^digits p := lt_of_le_of_lt hw hb
  have h1 := small_one p
  have hr (i : Axis m) : rate p i < 2^digits p := by
    cases i with
    | none => exact h1
    | some j => exact (p.width_le_stockWidth j).trans_lt (hw.trans hb)
  have hu (i j : Axis m) : (coeff i j).natAbs < 2^digits p := by
    unfold coeff
    split <;> simp [h1]
  simp only [rows,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and,
    both,bounds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨j,h|h⟩|h|h <;> subst r
  · exact ⟨hu _, (min_le_left _ _).trans_lt (hw.trans hb)⟩
  · simp only [Int.natAbs_neg,Int.natAbs_natCast]
    refine ⟨hu _,?_⟩
    simp only [lower]
    split
    · exact (min_le_left _ _).trans_lt he
    · exact he
  · exact ⟨hr,hw.trans hb⟩
  · simp only [Int.natAbs_neg,Int.natAbs_natCast]
    exact ⟨hr,hw.trans hb⟩

def height (m : ℕ) := m+1+(2*(m+1)+2)
def wireBound (m L : ℕ) := 2*(height m).size+1 + (2*(m+1).size+1) +
  height m * ((m+1) * (2*(m+L+1)+5)) + height m * (2*(m+L+1)+5)

theorem payload_length : (payload p a).length ≤ wireBound m p.fieldBits := by
  let e := (finSuccEquiv m).symm
  let rs := rows p a
  let k := m+1+rs.length
  have hk : k = height m := by unfold k rs height; rw [rows_length]
  have h₁ (i : Fin k) (j : Fin (m+1)) :
      (rational (mat e rs i j)).length ≤ 2*digits p+5 := by
    simp only [mat,Matrix.of_apply,A]
    cases finSumFinEquiv.symm i with
    | inl t =>
      change (rational (if j = t then -1 else 0)).length ≤ _
      split
      · simpa using rational_int p (z := -1) (by simpa using small_one p)
      · simpa using rational_int p (z := 0) (by simp)
    | inr t => exact rational_int p ((row_bound p a (rs.get_mem t)).1 _)
  have h₂ (i : Fin k) :
      (rational (rhs (m+1) rs i)).length ≤ 2*digits p+5 := by
    unfold rhs
    cases finSumFinEquiv.symm i with
    | inl _ => simpa using rational_int p (z := 0) (by simp)
    | inr t => exact rational_int p (row_bound p a (rs.get_mem t)).2
  have hr : (∑ i, (rationals ((mat e rs) i)).length) ≤
      height m * ((m+1) * (2*digits p+5)) := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => list_bits _ _ (h₁ i)))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hk.le
  change (system (mat e rs) (rhs (m+1) rs)).length ≤ _
  simp only [system,List.length_append,natural_length,flat_length,wireBound]
  refine Nat.add_le_add (Nat.add_le_add ?_ hr)
    ((list_bits _ _ h₂).trans (Nat.mul_le_mul_right _ hk.le))
  change 2*k.size+1+(2*(m+1).size+1) ≤ _
  rw [hk]

end CuttingStockProblem.Cells820.Windows
