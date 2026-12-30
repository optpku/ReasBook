/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Interval

/-! Exercise 9.10 in one dimension. Each rational row contributes one rounded
integer bound, a tautology, or a contradiction. Missing endpoints represent
unbounded directions. The scan counts row updates, not bit operations. -/
namespace FlatnessBits.Line

structure Bounds where
  lo : Option ℤ
  hi : Option ℤ
  deriving Repr

def Bounds.accept (r : Bounds) (z : ℤ) : Prop :=
  (∀ x ∈ r.lo, x ≤ z) ∧ (∀ y ∈ r.hi, z ≤ y)

def lower (l : Option ℤ) (x : ℤ) : ℤ :=
  match l with
  | none => x
  | some y => max y x

def upper (h : Option ℤ) (x : ℤ) : ℤ :=
  match h with
  | none => x
  | some y => min y x

def Bounds.update (r : Bounds) (a b : ℚ) : Bounds :=
  if a < 0 then ⟨some (lower r.lo ⌈b / a⌉), r.hi⟩
  else if 0 < a then ⟨r.lo, some (upper r.hi ⌊b / a⌋)⟩
  else if b < 0 then ⟨some 1, some 0⟩
  else r

theorem update_spec (r : Bounds) (a b : ℚ) (z : ℤ) :
    (r.update a b).accept z ↔ r.accept z ∧ (z : ℚ) * a ≤ b := by
  rcases r with ⟨lo,hi⟩
  rcases lt_trichotomy a 0 with hn | hz | hp
  · rw [← div_le_iff_of_neg hn, ← Int.ceil_le]
    cases lo <;> simp [Bounds.accept, Bounds.update, hn, lower] <;> tauto
  · subst a
    by_cases hb : b < 0
    · simp [Bounds.accept, Bounds.update, hb, not_le.mpr hb]
      omega
    · simp [Bounds.update, hb, le_of_not_gt hb]
  · rw [← le_div_iff₀ hp, ← Int.le_floor]
    cases hi <;> simp [Bounds.accept, Bounds.update, hp, not_lt.mpr hp.le, upper] <;> tauto

def Bounds.pick (r : Bounds) : Option ℤ :=
  match r.lo, r.hi with
  | none, none => some 0
  | some x, none => some x
  | none, some y => some y
  | some x, some y => if x ≤ y then some x else none

theorem pick_spec (r : Bounds) :
    (∀ z, r.pick = some z → r.accept z) ∧
      (r.pick = none ↔ ¬ ∃ z, r.accept z) := by
  rcases r with ⟨_ | x, _ | y⟩
  · simp [Bounds.pick, Bounds.accept]
  · simp [Bounds.pick, Bounds.accept]
    exact ⟨y, le_rfl⟩
  · simp [Bounds.pick, Bounds.accept]
    exact ⟨x, le_rfl⟩
  · by_cases h : x ≤ y
    · simp [Bounds.pick, Bounds.accept,h]
      exact ⟨x,le_rfl,h⟩
    · simp [Bounds.pick, Bounds.accept,h]
      omega

def scan : List (ℚ × ℚ) → Bounds → Bounds × ℕ
  | [], r => (r,0)
  | (a,b) :: l, r =>
    let result := scan l (r.update a b)
    (result.1, result.2 + 1)

theorem scan_count (rows : List (ℚ × ℚ)) (r : Bounds) : (scan rows r).2 = rows.length := by
  induction rows generalizing r with
  | nil => rfl
  | cons p l ih => cases p; simp [scan, ih]

theorem scan_spec (rows : List (ℚ × ℚ)) (r : Bounds) (z : ℤ) :
    (scan rows r).1.accept z ↔ r.accept z ∧ ∀ p ∈ rows, (z : ℚ) * p.1 ≤ p.2 := by
  induction rows generalizing r with
  | nil => simp [scan]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    simp [scan, ih, update_spec, and_assoc]

variable {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ)

def bounds : Bounds × ℕ :=
  scan (List.ofFn fun i ↦ (A i 0, b i)) ⟨none,none⟩

def search : Option (Fin 1 → ℤ) × ℕ :=
  let r := bounds A b
  (r.1.pick.map (fun z _ ↦ z), r.2)

theorem rows_processed : (search A b).2 = m := by
  simp [search, bounds, scan_count]

theorem bounds_spec (x : Fin 1 → ℤ) :
    (bounds A b).1.accept (x 0) ↔ Int.cast ∘ x ∈ rational_matrix_polyhedron A b := by
  rw [bounds, scan_spec, Interval.rows]
  simp only [Bounds.accept, Option.not_mem_none, IsEmpty.forall_iff, implies_true, true_and,
    List.mem_ofFn, Function.comp_apply]
  simp
  exact_mod_cast Iff.rfl

theorem search_correct :
    (∀ x, (search A b).1 = some x → Int.cast ∘ x ∈ rational_matrix_polyhedron A b) ∧
    ((search A b).1 = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  obtain ⟨hs, hn⟩ := pick_spec (bounds A b).1
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hx
    exact (bounds_spec A b _).mp (hs z hz)
  · simp only [search, Option.map_eq_none_iff, hn, contains_integral_point_iff]
    apply not_congr
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨fun _ ↦ z, (bounds_spec A b _).mp hz⟩
    · rintro ⟨x,hx⟩
      exact ⟨x 0, (bounds_spec A b x).mpr hx⟩

end FlatnessBits.Line
