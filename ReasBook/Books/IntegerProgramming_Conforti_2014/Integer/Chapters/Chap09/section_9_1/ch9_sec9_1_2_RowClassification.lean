/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerializedDomain
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordCases

/-! Positive-dimensional classification distinguishes emptiness and
unboundedness. Projecting these two cases to outside preserves the
old three-way interface and the actual cost of the same computation. -/
namespace FlatnessBits.RowClassification
open Polynomial
open WordCases (Case)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

inductive Outcome (m : ℕ) where
  | outside
  | full
  | fixed (i : Fin m)
  deriving DecidableEq, Repr

def forget : Case m → Outcome m
  | .empty | .unbounded => .outside
  | .full => .full
  | .fixed i => .fixed i

def inspect (xs : Bits) : Option (Case m × ℕ) := do
  let (a,t) ← SystemShape.check (n + 1) xs
  match a with
  | .empty => return (.empty,t)
  | .unbounded => return (.unbounded,t)
  | .compact =>
    let (i,u) ← RoutedRows.scan A b xs
    return (i.elim .full Case.fixed,t+u)

def classify (xs : Bits) : Option (Outcome m × ℕ) :=
  (inspect A b xs).map fun z ↦ (forget z.1,z.2)

def valid : Outcome m → Prop
  | .outside => ¬ (IsCompact (rational_matrix_polyhedron A b) ∧
      (rational_matrix_polyhedron A b).Nonempty)
  | .full => IsCompact (rational_matrix_polyhedron A b) ∧
      (interior (rational_matrix_polyhedron A b)).Nonempty
  | .fixed i => IsCompact (rational_matrix_polyhedron A b) ∧
      (rational_matrix_polyhedron A b).Nonempty ∧ BranchSearch.scan A b = some i ∧
      common_denominator_scaled_vector (A i) ≠ 0 ∧
      ∃ l : ℚ, ∀ x ∈ rational_matrix_polyhedron A b,
        integral_direction_linear_form (common_denominator_scaled_vector (A i)) x = (l : ℝ)

theorem branch (hc : IsCompact (rational_matrix_polyhedron A b))
    (hne : (rational_matrix_polyhedron A b).Nonempty) :
    valid A b ((BranchSearch.scan A b).elim .full Outcome.fixed) := by
  cases hs : BranchSearch.scan A b with
  | none => exact ⟨hc,BranchSearch.scan_complete A b hc hne hs⟩
  | some i =>
    obtain ⟨hn,l,hl⟩ := BranchSearch.scan_spec A b hs
    have he := Projection.encloses A b _ hc hl
    exact ⟨hc,hne,hs,hn,l,fun x hx ↦ le_antisymm (he x hx).2 (he x hx).1⟩

def correct : Case m → Prop
  | .empty => SystemShape.valid A b .empty
  | .unbounded => SystemShape.valid A b .unbounded
  | .full => valid A b .full
  | .fixed i => valid A b (.fixed i)

theorem forget_valid (a : Case m) (h : correct A b a) : valid A b (forget a) := by
  cases a with
  | empty => exact fun hc ↦ hc.2.ne_empty h
  | unbounded => exact fun hc ↦ h.2 hc.1.isBounded
  | full | fixed => exact h

theorem decisions {t k : ℕ} {a : SystemShape.Kind}
    (ht : SystemShape.check (n + 1) (system A b) = some (a, t))
    (hv : SystemShape.valid A b a)
    (hr : IsCompact (rational_matrix_polyhedron A b) →
      (rational_matrix_polyhedron A b).Nonempty → ∃ v,
      RoutedRows.scan A b (system A b) = some (BranchSearch.scan A b, v) ∧ v ≤ k) :
    ∃ z w, inspect A b (system A b) = some (z, w) ∧ w ≤ t+k ∧ correct A b z := by
  cases a with
  | empty => exact ⟨.empty,t,by simp [inspect,ht],Nat.le_add_right _ _,hv⟩
  | unbounded => exact ⟨.unbounded,t,by simp [inspect,ht],Nat.le_add_right _ _,hv⟩
  | compact =>
    obtain ⟨u,hu,hb⟩ := hr hv.1 hv.2
    have he := branch A b hv.1 hv.2
    refine ⟨(BranchSearch.scan A b).elim .full Case.fixed,t+u,
      by simp [inspect,ht,hu],Nat.add_le_add_left hb _,?_⟩
    cases hx : BranchSearch.scan A b <;> rw [hx] at he <;> exact he

theorem detailed (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ), ∃ a t,
    inspect U v (system U v) = some (a, t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) ∧ correct U v a := by
  obtain ⟨p,hp⟩ := SystemShape.certified (n+1)
  obtain ⟨r,hr⟩ := RoutedRows.scan_spec n
  refine ⟨p+r.comp (5*X+C (2*(n+1).size+2)),?_⟩
  intro m U v
  obtain ⟨a,t,ht,hb,hv⟩ := hp U v
  obtain ⟨z,w,hw,he,ha⟩ := decisions U v ht hv (hr U v)
  refine ⟨z,w,hw,he.trans ?_,ha⟩
  rw [eval_add,eval_comp]
  refine Nat.add_le_add hb (evalMono r ?_)
  rw [eval_add,eval_mul,eval_ofNat,eval_X,eval_C,← Nat.add_assoc]
  exact (size_bounds U v).2

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ), ∃ a t,
    classify U v (system U v) = some (a, t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) ∧ valid U v a := by
  obtain ⟨p,hp⟩ := detailed n
  refine ⟨p,?_⟩
  intro m U v
  obtain ⟨a,t,ht,hb,hv⟩ := hp U v
  exact ⟨forget a,t,by rw [classify,ht]; rfl,hb,forget_valid U v a hv⟩

end FlatnessBits.RowClassification
