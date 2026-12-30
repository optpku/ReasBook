/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClassifyInput

/-! A single canonical bit-string interface. Empty, unbounded, full
and fixed are distinct from failure to parse. The old classifier is
the image under forget, with exactly the same instruction subtotal. -/
namespace FlatnessBits.DetailedInput
open RowClassification SystemReader Polynomial
open WordCases (Case)

def decideInput : (s : Input) → Bits → Option (Case s.m × ℕ)
  | ⟨_,0,A,b⟩,xs => do
    let (ok,t) ← SerializedDomain.check A b xs
    return (if ok then .full else .empty,t)
  | ⟨_,_+1,A,b⟩,xs => inspect A b xs

def run (xs : Bits) : Option ((Σ m, Case m) × ℕ) := do
  let (s,t) ← CanonicalInput.decode xs
  let (a,u) ← decideInput s xs
  return (⟨s.m,a⟩,t+u)

theorem project_input (s : Input) (xs : Bits) :
    ClassifyInput.decideInput s xs =
      (decideInput s xs).map (fun z ↦ (forget z.1,z.2)) := by
  obtain ⟨m,d,A,b⟩ := s
  cases d with
  | succ => rfl
  | zero =>
    simp only [ClassifyInput.decideInput,decideInput]
    cases SerializedDomain.check A b xs with
    | none => rfl
    | some z =>
      obtain ⟨ok,t⟩ := z
      cases ok <;> rfl

theorem compatible (xs : Bits) :
    ClassifyInput.run xs =
      (run xs).map (fun z ↦ (⟨z.1.1,forget z.1.2⟩,z.2)) := by
  unfold ClassifyInput.run run
  cases CanonicalInput.decode xs with
  | none => rfl
  | some z =>
    obtain ⟨s,t⟩ := z
    simp only [Option.bind_eq_bind,Option.bind_some,project_input]
    cases decideInput s xs <;> rfl

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  rw [← ClassifyInput.malformed,compatible]
  cases run xs <;> simp

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def valid : Case m → Prop
  | .empty => rational_matrix_polyhedron A b = ∅
  | .unbounded => (rational_matrix_polyhedron A b).Nonempty ∧
      ¬ Bornology.IsBounded (rational_matrix_polyhedron A b)
  | .full => IsCompact (rational_matrix_polyhedron A b) ∧
      (interior (rational_matrix_polyhedron A b)).Nonempty
  | .fixed i => IsCompact (rational_matrix_polyhedron A b) ∧
      (rational_matrix_polyhedron A b).Nonempty ∧
      common_denominator_scaled_vector (A i) ≠ 0 ∧
      ∃ l : ℚ, ∀ x ∈ rational_matrix_polyhedron A b,
        integral_direction_linear_form (common_denominator_scaled_vector (A i)) x = (l : ℝ)

theorem leaf (U : Matrix (Fin m) (Fin 0) ℚ) (v : Fin m → ℚ) :
    valid U v (if DomainTest.check U v then .full else .empty) := by
  have h := ClassifyInput.leaf U v
  cases e : DomainTest.check U v <;> rw [e] at h
  · exact h
  · have he : rational_matrix_polyhedron U v = Set.univ := h
    change IsCompact (rational_matrix_polyhedron U v) ∧ _
    rw [he,interior_univ]
    exact ⟨isCompact_univ,Set.univ_nonempty⟩

theorem lift_valid (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ)
    (a : Case m) (h : correct U v a) : valid U v a := by
  cases a with
  | empty | unbounded | full => exact h
  | fixed i => exact ⟨h.1,h.2.1,h.2.2.2⟩

theorem decided (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ), ∃ a t,
    decideInput ⟨m,n,U,v⟩ (system U v) = some (a, t) ∧
      t ≤ p.eval (system U v).length ∧ valid U v a := by
  cases n with
  | zero =>
    obtain ⟨p,hp⟩ := SerializedDomain.certified 0
    refine ⟨p,?_⟩
    intro m U v
    obtain ⟨t,ht,hb⟩ := hp U v
    refine ⟨_,t,?_,hb,leaf U v⟩
    simp only [decideInput,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  | succ n =>
    obtain ⟨p,hp⟩ := RowClassification.detailed n
    refine ⟨p,?_⟩
    intro m U v
    obtain ⟨a,t,ht,hb,hv⟩ := hp U v
    exact ⟨a,t,ht,hb.trans (evalMono _ (size_bounds U v).1),lift_valid U v a hv⟩

theorem textbook (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ), ∃ a t,
    run (system A b) = some (⟨m,a⟩,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) ∧ valid A b a := by
  obtain ⟨p,hp⟩ := CanonicalInput.encoded
  obtain ⟨q,hq⟩ := decided d
  refine ⟨(p+q).comp (5*X+C (2*d.size+2)),?_⟩
  intro m A b
  obtain ⟨t,ht,hb⟩ := hp ⟨m,d,A,b⟩
  obtain ⟨a,u,hu,hc,ha⟩ := hq A b
  refine ⟨a,t+u,?_,?_,ha⟩
  · simp only [Input.encode] at ht
    simp only [run,ht,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [eval_comp]
    refine le_trans ?_ (evalMono (p+q) (x := (system A b).length) ?_)
    · rw [eval_add]
      exact Nat.add_le_add hb hc
    · simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_C]
      rw [← Nat.add_assoc]
      exact (size_bounds A b).2

end FlatnessBits.DetailedInput
