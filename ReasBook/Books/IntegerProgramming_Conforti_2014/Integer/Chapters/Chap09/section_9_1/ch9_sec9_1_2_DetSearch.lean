/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetPolynomial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundingBits

/-! Use the binary determinant checks during the search, including all
rejected candidates. Totality of the checker lets the search extract its
actual receipt without a fallback value. -/
namespace FlatnessBits.DetSearch
open RationalGrid RoundingSearch
open FlatnessGeometry

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def inspect (p : Data n) : Bool × ℕ :=
  (DetSandwich.test A b p.1 p.2).get (by rw [DetSandwich.execution]; rfl)

theorem inspect_spec (p : Data n) :
    inspect A b p = (accept A b p, DetSandwich.subtotal A b p.1 p.2) :=
  Option.get_of_eq_some _ (DetSandwich.execution _ _ _ _)

def scan : List (Data n) → (Option (Data n) × ℕ) × ℕ
  | [] => ((none, 0), 0)
  | p :: ps =>
    let (ok,t) := inspect A b p
    if ok then ((some p, 1), t) else
      let ((r,c),u) := scan ps
      ((r,c+1),t+u)

theorem scan_eq (xs : List (Data n)) :
    (scan A b xs).1 = RoundingLoop.scan A b xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    cases h : accept A b p <;> simp [scan,inspect_spec,h,RoundingLoop.scan,← ih]

theorem scan_bound (xs : List (Data n)) (u : ℕ)
    (hu : ∀ p ∈ xs, (inspect A b p).2 ≤ u) :
    (scan A b xs).2 ≤ (scan A b xs).1.2 * u := by
  induction xs with
  | nil => simp [scan]
  | cons p ps ih =>
    have h := hu p (by simp)
    have ht := ih (fun q hq ↦ hu q (List.mem_cons_of_mem _ hq))
    rw [scan]
    cases he : inspect A b p with
    | mk ok t =>
      rw [he] at h
      cases ok
      · simp only [Bool.false_eq_true, if_false, Nat.succ_mul]
        rw [Nat.add_comm (_ * _)]
        exact Nat.add_le_add h ht
      · simpa using h

def loop (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))
    (k : ℕ) (h : k ≤ level A b hi hk) : (Data n × ℕ) × ℕ :=
  match he : scan A b (grid n k) with
  | ((some p,c),t) => ((p,c),t)
  | ((none,c),t) =>
    let z := loop hi hk (k+1) (RoundingLoop.advance A b hi hk h (by
      rw [← scan_eq,he]))
    ((z.1.1,c+z.1.2),t+z.2)
termination_by level A b hi hk - k
decreasing_by
  have := RoundingLoop.advance A b hi hk h (by rw [← scan_eq,he])
  omega

theorem loop_spec (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))
    (k : ℕ) (h : k ≤ level A b hi hk) :
    (loop A b hi hk k h).1 = RoundingLoop.loop A b hi hk k h := by
  have hs := scan_eq A b (grid n k)
  rw [loop,RoundingLoop.loop]
  split <;> rename_i he <;> rw [he] at hs
  · split <;> rename_i hf <;> rw [hf] at hs
    · simpa using hs
    · simp at hs
  · have hl := RoundingLoop.advance A b hi hk h (by rw [← hs])
    split <;> rename_i hf <;> rw [hf] at hs
    · simp at hs
    · simp only [loop_spec hi hk (k+1) hl,(Prod.mk.inj hs).2]
termination_by level A b hi hk - k

theorem loop_bound (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))
    (k : ℕ) (h : k ≤ level A b hi hk) (u : ℕ)
    (hu : ∀ j ≤ level A b hi hk, ∀ p ∈ grid n j, (inspect A b p).2 ≤ u) :
    (loop A b hi hk k h).2 ≤ (loop A b hi hk k h).1.2 * u := by
  have hs := scan_bound A b (grid n k) u (hu k h)
  rw [loop]
  split <;> rename_i he <;> rw [he] at hs
  · exact hs
  · have hl := RoundingLoop.advance A b hi hk h (by rw [← scan_eq,he])
    simp only [Nat.add_mul]
    exact Nat.add_le_add hs (loop_bound hi hk (k+1) hl u hu)
termination_by level A b hi hk - k

def run : Option ((Data n × ℕ) × ℕ) :=
  if h : DomainTest.check A b then
    let hd := (DomainTest.check_iff A b).mp h
    some (loop A b hd.1 hd.2 0 (Nat.zero_le _))
  else none

theorem agrees : (run A b).map Prod.fst = RoundingLoop.run A b := by
  unfold run RoundingLoop.run
  split <;> simp [loop_spec]

def first (xs : Bits) : Option ((Bits × ℕ) × ℕ) := do
  let s ← SystemReader.decode xs
  let (((C,a),k),t) ← run s.A s.b
  return ((system (innerMatrix C) a,k),t)

theorem first_eq (xs : Bits) : (first xs).map Prod.fst = RoundingBits.first xs := by
  cases h : SystemReader.decode xs with
  | none => simp [first,RoundingBits.first,h]
  | some s =>
    have he := agrees s.A s.b
    cases hr : run s.A s.b <;> simp [first,RoundingBits.first,h,← he,hr]

end FlatnessBits.DetSearch
