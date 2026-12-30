/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CompactTape
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoxProgram

/-! Apply the textbook witness box only to a nonempty unbounded system.
On compact inputs the original equalities and the exact image are retained.
The box preserves existence, but can remove other feasible points. -/
namespace FlatnessBits.GlobalDescent
open BranchSearch LiftPath Polynomial
open FixedDescent (Runner)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def Reduced : Answer n → Prop
  | none => ¬ contains_integral_point (rational_matrix_polyhedron A b)
  | some r => r.ready ∧ r.image ⊆ points A b ∧
      (contains_integral_point (rational_matrix_polyhedron A b) ↔
       contains_integral_point (rational_matrix_polyhedron r.s.A r.s.b))

theorem of_exact {a : Answer n} (h : Valid A b a) : Reduced A b a := by
  cases a with
  | none => exact h
  | some r => exact ⟨h.1, h.2.ge, feasible A b r h⟩

theorem of_box {a : Answer n} (h : Valid (BoxReduction.matrix A) (BoxReduction.boundedRhs A b) a) :
    Reduced A b a := by
  cases a with
  | none => exact fun hx ↦ h ((BoxReduction.feasible_iff A b).mpr hx)
  | some r =>
    refine ⟨h.1, ?_, (BoxReduction.feasible_iff A b).symm.trans (feasible _ _ r h)⟩
    rw [← h.2]
    exact fun _ hz ↦ BoxReduction.original A b (BoxReduction.radius A b) hz

/-- No matrix or precomputed radius argument. The child is decoded from
the exact word emitted by the bounded-system program. -/
def boxed (n : ℕ) (input : Bits) (prior : ℕ) : Option (Answer n × ℕ) := do
  let p := BoxProgram.routine n
  let (xs, u) ← FlatnessBits.run p.code input (p.fuel input.length)
  let (a, w) ← CompactChild.run n xs
  return (a, prior + u + w)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem boxed_trace {a : Answer n} {prior t : ℕ}
    (h : boxed n (system A b) prior = some (a, t)) :
    let B := BoxReduction.matrix A
    let w := BoxReduction.boundedRhs A b
    let p := BoxProgram.routine n
    ∃ u d z, FlatnessBits.run p.code (system A b) (p.fuel (system A b).length) =
        some (system B w, u) ∧
      CanonicalInput.decode (system B w) = some (⟨_, n, B, w⟩, d) ∧
      CompactDescent.run B w (system B w) = some (a, z) ∧
      t = prior + u + d + z := by
  intro B w p
  obtain ⟨u, hu⟩ := BoxProgram.emits A b
  change FlatnessBits.run p.code (system A b) (p.fuel (system A b).length) =
    some (system B w, u) at hu
  unfold boxed at h
  change (FlatnessBits.run p.code (system A b) (p.fuel (system A b).length) >>= _) = _ at h
  rw [hu] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨⟨x, v⟩, hx, he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨d, z, hd, hz, hv⟩ := CompactChild.trace B w hx
  exact ⟨u, d, z, hu, hd, hz, by omega⟩

theorem boxed_bound (n : ℕ) : ∃ q : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (t : ℕ), ∃ a v,
    boxed n (system A b) t = some (a, v) ∧ Reduced A b a ∧
      v + size a ≤ t + q.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := CompactChild.certified n
  obtain ⟨r, hr⟩ := BoxProgram.textbook n
  refine ⟨r + p.comp r, ?_⟩
  intro m U v t
  obtain ⟨u, hu, hl, hb⟩ := hr U v
  obtain ⟨a, z, hz, ha, hw⟩ := hp (BoxReduction.matrix U) (BoxReduction.boundedRhs U v)
    (BoxReduction.compact U v (BoxReduction.radius U v))
  refine ⟨a, t + u + z, ?_, of_box U v ha, ?_⟩
  · unfold boxed
    refine feed hu ?_
    refine feed hz ?_
    rfl
  · rw [eval_add, eval_comp, Nat.add_assoc (t + u), Nat.add_assoc t]
    exact Nat.add_le_add_left (Nat.add_le_add hb (hw.trans (evalMono p (hl.le.trans hb)))) _

def positive : Runner m (n + 1) := fun U v xs ↦ do
  let (k, t) ← RowClassification.inspect U v xs
  if k = .unbounded then boxed (n + 1) xs t
  else CompactDescent.after CompactDescent.run U v xs k t

def run {m : ℕ} : {n : ℕ} → Runner m n
  | 0 => CompactDescent.leaf
  | _+1 => positive

variable (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ)

theorem compact_of {k : WordCases.Case m} (h : RowClassification.correct U v k)
    (hk : k ≠ .unbounded) : IsCompact (rational_matrix_polyhedron U v) := by
  cases k with
  | empty => rw [show rational_matrix_polyhedron U v = ∅ from h]; exact isCompact_empty
  | unbounded => exact (hk rfl).elim
  | full | fixed => exact h.1

theorem same {k : WordCases.Case m} {t : ℕ}
    (h : RowClassification.inspect U v (system U v) = some (k, t))
    (hk : k ≠ .unbounded) :
    positive U v (system U v) = CompactDescent.run U v (system U v) := by
  rw [CompactDescent.run, CompactDescent.advance, positive, h]
  simp only [Option.bind_eq_bind, Option.bind_some, if_neg hk]

theorem certified (n : ℕ) : ∃ q : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), ∃ a t,
    run A b (system A b) = some (a, t) ∧ Reduced A b a ∧
      t + size a ≤ q.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := CompactDescent.certified n
  cases n with
  | zero =>
    refine ⟨p, ?_⟩
    intro m A b
    have hc : IsCompact (rational_matrix_polyhedron A b) := Set.Subsingleton.isCompact
      (fun x _ y _ ↦ Subsingleton.elim x y)
    obtain ⟨a, t, ht, ha, hb⟩ := hp A b hc
    rw [CompactDescent.run] at ht
    exact ⟨a, t, ht, of_exact A b ha, hb⟩
  | succ n =>
    obtain ⟨q, hq⟩ := RowClassification.detailed n
    obtain ⟨r, hr⟩ := boxed_bound (n + 1)
    refine ⟨p + (q + r), ?_⟩
    intro m A b
    obtain ⟨k, t, ht, hb, hk⟩ := hq A b
    rw [run, eval_add, eval_add]
    by_cases he : k = .unbounded
    · obtain ⟨a, w, hw, ha, hy⟩ := hr A b t
      refine ⟨a, w, ?_, ha, (hy.trans (Nat.add_le_add_right hb _)).trans (Nat.le_add_left _ _)⟩
      rw [positive]
      refine feed ht ?_
      simpa only [if_pos he] using hw
    · obtain ⟨a, w, hw, ha, hy⟩ := hp A b (compact_of A b hk he)
      exact ⟨a, w, (same A b ht he).trans hw, of_exact A b ha, hy.trans (Nat.le_add_right _ _)⟩

end FlatnessBits.GlobalDescent
