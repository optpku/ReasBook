/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_PathSize

/-! Count the machine calls during the actual short-circuiting search.
Outer none means execution failure; some (none,t) means the completed
search has no solution. The counter here covers leaf and full-dimensional
calls. Back substitution is recorded separately in the successful witness.
Projection, row operations, traversal and conversions are not charged. -/

namespace FlatnessBits.Metered
open BranchSearch Binary Projection
variable {m n : ℕ}

abbrev Call := ∀ {m n : ℕ}, Matrix (Fin m) (Fin (n + 1)) ℚ → (Fin m → ℚ) →
  Option (Sum (Fin (n + 1) → ℤ) (Fin (n + 1) → ℤ) × ℕ)

def dispatch (f : Call) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) :
    Option (Decision n × ℕ) := do
  if (extrema A b 0).isNone then return (.infeasible,0)
  let (a,t) ← match scan A b with
    | some i => some (Sum.inr (common_denominator_scaled_vector (A i)),0)
    | none => f A b
  match a with
  | .inl z => return (.point z,t)
  | .inr d =>
    match extrema A b d with
    | none => return (.infeasible,t)
    | some (l,u) => return (.split d l u,t)

def Calls (f : Call) (s : FullStep) (p : Polynomial ℕ) : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ t, f A b = some (s A b,t) ∧ t ≤ p.eval (rational_linear_system_encoding_size A b)

theorem pipeline_calls (s : Pipeline) (ts : Terms) (ht : ∀ x, fuel ts x = s.bound.eval x)
    (hp : ∀ n, PolytopeCorrect s n) :
    ∃ p, Calls (fun A b ↦ readResult s ts A b) (full s ts) p := by
  obtain ⟨p,h⟩ := decoded_cost s ts ht hp
  refine ⟨p,?_⟩
  intro l k A b hi hc
  obtain ⟨c,t,hr,_,hs⟩ := h A b hi hc
  exact ⟨t,by simp [full,hr],hs⟩

theorem dispatch_spec {f : Call} {s : FullStep} {p : Polynomial ℕ} (h : Calls f s p)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ t, dispatch f A b = some (plan s A b,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  by_cases hne : (rational_matrix_polyhedron A b).Nonempty
  · obtain ⟨l,u,he⟩ := extrema_nonempty A b 0 hc hne
    cases hr : scan A b with
    | some i =>
      obtain ⟨_,v,hv⟩ := scan_spec A b hr
      exact ⟨0,by simp [dispatch,plan,he,hr,hv],Nat.zero_le _⟩
    | none =>
      obtain ⟨t,ht,hb⟩ := h A b (scan_complete A b hc hne hr) hc
      refine ⟨t,?_,hb⟩
      simp only [dispatch,plan,he,Option.isNone_some,Bool.false_eq_true,if_false,hr,
        ht,Option.bind_eq_bind,Option.bind,Option.pure_def]
      cases s A b with
      | inl z => rfl
      | inr d =>
        dsimp only
        cases extrema A b d <;> rfl
  · have he := (extrema_none A b 0 hc).mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    exact ⟨0,by simp [dispatch,plan,he],Nat.zero_le _⟩

abbrev ResultBits (n : ℕ) := Option (Option (Witness n) × ℕ)

/-- Accumulate time spent even in subtrees that have no witness. -/
def first (f : ℤ → ResultBits n) : List ℤ → ResultBits n
  | [] => some (none,0)
  | j :: js => do
    let (r,t) ← f j
    match r with
    | some z => return (some z,t)
    | none =>
      let (q,u) ← first f js
      return (q,t + u)

def Within {α : Type} (x : Option (α × ℕ)) (a : α) (b : ℕ) :=
  ∃ t, x = some (a,t) ∧ t ≤ b

theorem first_spec (f : ℤ → ResultBits n) (g : ℤ → Option (Witness n)) (xs : List ℤ)
    (b : ℕ) (h : ∀ j ∈ xs, Within (f j) (g j) b) :
    Within (first f xs) (xs.findSome? g) (xs.length * b) := by
  induction xs with
  | nil => exact ⟨0,rfl,Nat.zero_le _⟩
  | cons j js ih =>
    obtain ⟨t,ht,hb⟩ := h j List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul]
    cases hg : g j with
    | some r =>
      exact ⟨t,by simp [first,ht,hg,List.findSome?],by omega⟩
    | none =>
      obtain ⟨u,hu,hc⟩ := ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi)
      exact ⟨t + u,by simp [first,ht,hg,hu,List.findSome?],by omega⟩

abbrev ChildRun (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → ResultBits n

def layer (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (child : ChildRun m n) (j : ℤ) : ResultBits (n + 1) := do
  if ¬ coefficientGcd c.d ∣ j then return (none,0)
  let (r,t) ← child (c.childA A) (c.childb A b j)
  match r with
  | none => return (none,t)
  | some y =>
    let z ← liftBits c.D (c.origin j) y
    return (some z,t)

theorem layer_spec (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (child : ChildRun m n) (old : Scan m n) (j : ℤ) (p : ℕ)
    (h : coefficientGcd c.d ∣ j →
      Within (child (c.childA A) (c.childb A b j)) (old (c.childA A) (c.childb A b j)) p) :
    Within (layer c A b child j) (atLayer c A b old j) p := by
  by_cases hd : coefficientGcd c.d ∣ j
  · obtain ⟨t,ht,hb⟩ := h hd
    refine ⟨t,?_,hb⟩
    cases he : old (c.childA A) (c.childb A b j) <;>
      simp [atLayer,layer,hd,ht,he,liftBits_spec]
  · exact ⟨0,by simp [atLayer,layer,hd],Nat.zero_le _⟩

def visit (f : Call) {m : ℕ} : {n : ℕ} → ChildRun m n
  | 0, _, b =>
    let r := leafRun b
    some (r.answer.map Witness.seed,r.bits)
  | _ + 1, A, b => do
    let (a,t) ← dispatch f A b
    match a with
    | .infeasible => return (none,t)
    | .point z => return (some (Witness.seed z),t)
    | .split d l u =>
      let c := makeCut d l u
      let (r,k) ← first (layer c A b (visit f)) c.levels
      return (r,t + k)

end FlatnessBits.Metered
