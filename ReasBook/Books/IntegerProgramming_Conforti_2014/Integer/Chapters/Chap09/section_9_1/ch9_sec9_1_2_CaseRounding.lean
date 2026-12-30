/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CaseAgreement
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerializedRounding

/-! Decode and classify once. Keep the row on a fixed branch and
only call the rounding search on the full branch. The budget covers
executed routines and the length of the returned ellipsoid word. -/
namespace FlatnessBits.CaseRounding
open SystemReader Polynomial FrameRounding
open WordCases (Case)

def next (s : Input) (a : Case s.m) (t : ℕ) :
    Option (Option (Bits × ℕ) × ℕ) := do
  match a with
  | .full =>
    let (y, c, u) ← NormalizedRounding.solve s.A s.b
    return (some (y, c), t+u)
  | _ => return (none, t)

def run (xs : Bits) : Option ((Σ m, Case m) × Option (Bits × ℕ) × ℕ) := do
  let (s, t) ← CanonicalInput.decode xs
  let (a, u) ← DetailedInput.decideInput s xs
  let (e, w) ← next s a (t+u)
  return (⟨s.m, a⟩, e, w)

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem link (a : Case m) (t : ℕ)
    (hr : DetailedInput.run (system A b) = some (⟨m, a⟩, t)) :
    run (system A b) = (next ⟨m, n, A, b⟩ a t).map (fun z ↦ (⟨m, a⟩, z)) := by
  obtain ⟨_, hp⟩ := CanonicalInput.encoded
  obtain ⟨i, he, _⟩ := hp ⟨m, n, A, b⟩
  simp only [Input.encode] at he
  obtain ⟨_, hq⟩ := DetailedInput.decided n
  obtain ⟨c, v, hc, _⟩ := hq A b
  simp only [DetailedInput.run, he, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hr
  have e : c = a := eq_of_heq (Sigma.mk.inj hr.1).2
  subst c
  rw [← hr.2]
  simp only [run, he, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases next ⟨m, n, A, b⟩ a (i+v) <;> rfl

theorem solve_bound (n : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    DetailedInput.valid A b .full → ∃ y c u,
      NormalizedRounding.solve A b = some (y, c, u) ∧
      u + y.length ≤ p.eval (rational_linear_system_encoding_size A b) ∧
      Valid A b y ∧ c ≤ k := by
  obtain ⟨p, k, hp⟩ := NormalizedRounding.textbook n
  refine ⟨p, k, ?_⟩
  intro m A b h
  obtain ⟨ans, t, ht, hb, ha⟩ := hp A b
  cases ans with
  | none => exact (ha ⟨h.2, h.1⟩).elim
  | some z =>
    obtain ⟨y, c⟩ := z
    obtain ⟨_, hq⟩ := CanonicalInput.encoded
    obtain ⟨v, hv, _⟩ := hq ⟨m, n, A, b⟩
    simp only [Input.encode] at hv
    have hh := (DomainTest.check_iff A b).mpr ⟨h.2, h.1⟩
    cases e : NormalizedRounding.solve A b with
    | none => simp [NormalizedRounding.run, hv, ReducedDomain.execution, hh, e] at ht
    | some z =>
      obtain ⟨w, j, u⟩ := z
      simp only [NormalizedRounding.run, hv, Option.bind_eq_bind, Option.bind_some,
        ReducedDomain.execution, hh, Bool.not_true, Bool.false_eq_true, if_false, e,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht
      exact ⟨w, j, u, rfl, le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _) hb, ha⟩

theorem textbook (n : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), ∃ a e t,
    run (system A b) = some (⟨m, a⟩, e, t) ∧
    t + e.elim 0 (fun z ↦ z.1.length) ≤ p.eval (rational_linear_system_encoding_size A b) ∧
    DetailedInput.valid A b a ∧ WordCases.agrees A b a ∧
    match e with
    | none => a ≠ .full
    | some (y, c) => a = .full ∧ Valid A b y ∧ c ≤ k := by
  obtain ⟨p, hp⟩ := DetailedInput.textbook n
  obtain ⟨q, k, hq⟩ := solve_bound n
  refine ⟨p+q, k, ?_⟩
  intro m A b
  obtain ⟨a, t, hr, hb, ha⟩ := hp A b
  have hw := (CaseAgreement.exact_case A b a t hr).1
  rw [link A b a t hr, eval_add]
  cases a with
  | full =>
    obtain ⟨y, c, u, hu, hv, hc⟩ := hq A b ha
    refine ⟨.full, some (y, c), t+u, ?_, ?_, ha, hw, rfl, hc⟩
    · simp [next, hu]
    · exact Nat.add_assoc t u y.length ▸ Nat.add_le_add hb hv
  | empty | unbounded | fixed =>
    exact ⟨_, none, t, rfl, hb.trans (Nat.le_add_right _ _), ha, hw, by simp⟩

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  rw [← CanonicalInput.agrees]
  cases he : CanonicalInput.decode xs with
  | none => simp [run, he]
  | some z =>
    obtain ⟨s, t⟩ := z
    have hx := CanonicalInput.sound _ _ _ he
    subst xs
    obtain ⟨m, d, A, b⟩ := s
    obtain ⟨_, _, hp⟩ := textbook d
    obtain ⟨a, ans, u, hu, _⟩ := hp A b
    rw [Input.encode, hu]
    simp

end FlatnessBits.CaseRounding
