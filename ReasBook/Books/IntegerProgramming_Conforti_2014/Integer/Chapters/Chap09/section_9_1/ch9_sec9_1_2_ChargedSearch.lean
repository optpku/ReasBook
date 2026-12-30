/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InclusionCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundingLoop

/-! Meter the comparison subroutines throughout the rational search.
The cost counts only calls inside InclusionCost.verify. The first number
returned by a scan counts candidates. The second sums instruction receipts. -/
namespace FlatnessBits.ChargedSearch
open RationalGrid RoundingSearch

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def charge (p : Data n) :=
  if p.1.det ≠ 0 ∧ BoundedTest.check A b = true then
    InclusionCost.charge (InclusionCost.rows A b p.1 p.2)
  else 0

def scan : List (Data n) → Option ((Option (Data n) × ℕ) × ℕ)
  | [] => some ((none, 0), 0)
  | p :: ps => do
    let (ok,t) ← InclusionCost.verify A b p.1 p.2
    if ok then return ((some p, 1), t)
    let ((r,c),u) ← scan ps
    return ((r, c+1), t+u)

theorem scan_spec (xs : List (Data n)) :
    scan A b xs = some (RoundingLoop.scan A b xs,
      ((xs.take (RoundingLoop.scan A b xs).2).map (charge A b)).sum) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have ev : InclusionCost.verify A b p.1 p.2 = some (accept A b p, charge A b p) :=
      InclusionCost.verify_spec A b _ _
    cases h : accept A b p <;> simp [scan,ev,h,ih,RoundingLoop.scan]

def loop (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))
    (k : ℕ) (h : k ≤ level A b hi hk) : Option ((Data n × ℕ) × ℕ) :=
  match he : scan A b (grid n k) with
  | none => none
  | some ((some p,c),t) => some ((p,c),t)
  | some ((none,c),t) => do
    let ((p,d),u) ← loop hi hk (k+1) (RoundingLoop.advance A b hi hk h (by
      rw [scan_spec] at he
      rw [(Prod.mk.inj (Option.some.inj he)).1]))
    return ((p,c+d),t+u)
termination_by level A b hi hk - k
decreasing_by
  rw [scan_spec] at he
  have hf := (Prod.mk.inj (Option.some.inj he)).1
  have := RoundingLoop.advance A b hi hk h (by rw [hf])
  omega

def subtotal (j : ℕ) :=
  (((grid n j).take (RoundingLoop.scan A b (grid n j)).2).map (charge A b)).sum

theorem loop_spec (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) (k : ℕ) (h : k ≤ level A b hi hk) :
    loop A b hi hk k h = some (RoundingLoop.loop A b hi hk k h,
      ∑ j ∈ Finset.Ico k (level A b hi hk + 1), subtotal A b j) := by
  have es : scan A b (grid n k) = some (RoundingLoop.scan A b (grid n k), subtotal A b k) :=
    scan_spec A b _
  rw [loop, RoundingLoop.loop]
  split
  · rename_i he
    rw [he] at es
    contradiction
  · rename_i p c t he
    rw [he] at es
    obtain ⟨ex,et⟩ := Prod.mk.inj (Option.some.inj es)
    have eq : k = level A b hi hk := by
      by_contra hn
      have hf := RoundingLoop.failed A b ((first A b hi hk).2 k (Nat.lt_of_le_of_ne h hn))
      simp [hf] at ex
    split
    · rename_i q d eh
      rw [eh] at ex
      subst k
      simpa [et] using ex
    · rename_i d eh
      simp [eh] at ex
  · rename_i c t he
    rw [he] at es
    obtain ⟨ex,et⟩ := Prod.mk.inj (Option.some.inj es)
    have hl := RoundingLoop.advance A b hi hk h (by rw [← ex])
    split
    · rename_i q d eh
      simp [eh] at ex
    · rename_i d eh
      have ed : c = d := (Prod.mk.inj (ex.trans eh)).2
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le h)]
      simp [loop_spec hi hk (k+1) hl,ed,et]
termination_by level A b hi hk - k

def run : Option ((Data n × ℕ) × ℕ) :=
  if h : DomainTest.check A b then
    let hd := (DomainTest.check_iff A b).mp h
    loop A b hd.1 hd.2 0 (Nat.zero_le _)
  else none

theorem agrees : (run A b).map Prod.fst = RoundingLoop.run A b := by
  unfold run RoundingLoop.run
  split <;> simp [loop_spec]

end FlatnessBits.ChargedSearch
