/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackRounding
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentInput

/-! Propagate the change of rounding evaluator across compact descent.
Fixed rows and decoding costs are shared, so the factor is independent
of the recursion depth. -/
namespace FlatnessBits.StackDescent
open LiftPath FixedDescent
variable {m n : ℕ}

def Refines {α : Type} (old new : Option (α × ℕ)) : Prop :=
  ∀ {a t}, old = some (a, t) → ∃ u, new = some (a, u) ∧ t ≤ u ∧ u ≤ 3 * t

theorem identical {α : Type} (x : Option (α × ℕ)) : Refines x x :=
  fun {_ t} h ↦ ⟨t, h, le_rfl, by omega⟩

theorem feed {α β : Type} {x : Option α} {f g : α → Option (β × ℕ)}
    (h : ∀ a, Refines (f a) (g a)) : Refines (x >>= f) (x >>= g) := by
  cases x with
  | none => exact identical none
  | some a => exact h a

theorem carry {α β : Type} (f : α → β) (t : ℕ) {x y : Option (α × ℕ)}
    (h : Refines x y) : Refines
      (do let (a, u) ← x; return (f a, t + u))
      (do let (a, u) ← y; return (f a, t + u)) := by
  intro b k hb
  obtain ⟨⟨a, u⟩, ha, he⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨v, hv, lo, hi⟩ := h ha
  change some (f a, t + u) = some (b, k) at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨t + v, by rw [hv]; rfl, by omega, by omega⟩

def Sim (f g : Runner m n) := ∀ A b xs, Refines (f A b xs) (g A b xs)

theorem call {f g : Runner m n} (ih : Sim f g) (xs : Bits) :
    Refines (ChildTape.call f xs) (ChildTape.call g xs) := by
  unfold ChildTape.call
  apply feed
  rintro ⟨⟨M, r⟩, d⟩
  exact carry id d (ih M r xs)

theorem descend_same {f g : Runner m n} (ih : Sim f g)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (i : Fin m) (xs : Bits) :
    Refines (descend f A b i xs) (descend g A b i xs) := by
  unfold descend
  apply feed
  rintro ⟨⟨d, l, _ | j⟩, t⟩
  · exact identical _
  apply feed
  rintro ⟨⟨c, z⟩, e⟩
  apply feed
  rintro ⟨⟨M, r⟩, w⟩
  apply feed
  rintro ⟨ys, u⟩
  exact carry (push c.D z) (t + e + w + u) (call ih ys)

def after (child : Runner m n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (xs : Bits) (k : WordCases.Case m) (t : ℕ) : Option (Answer (n + 1) × ℕ) := do
  match k with
  | .empty => return (none, t)
  | .unbounded => none
  | .full =>
    let (y, _, u) ← StackRounding.solve A b
    return (some ⟨⟨m, n + 1, A, b⟩, some y, .stop⟩, t + u)
  | .fixed i =>
    let (a, u) ← descend child A b i xs
    return (a, t + u)

theorem after_same {f g : Runner m n} (ih : Sim f g)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (xs : Bits)
    (k : WordCases.Case m) (t : ℕ) :
    Refines (CompactDescent.after f A b xs k t) (after g A b xs k t) := by
  cases k with
  | empty | unbounded => exact identical _
  | fixed i => exact carry id t (descend_same ih A b i xs)
  | full =>
    intro a s h
    rw [CompactDescent.after] at h
    obtain ⟨⟨y, c, u⟩, hy, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, lo, hi⟩ := StackRounding.same_solve A b hy
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t + v, by simp [after, hv], by omega, by omega⟩

def compact {m : ℕ} : {n : ℕ} → Runner m n
  | 0 => CompactDescent.leaf
  | _ + 1 => fun A b xs ↦ do
    let (k, t) ← RowClassification.inspect A b xs
    after compact A b xs k t

theorem compact_same (n : ℕ) : Sim (m := m) (n := n) CompactDescent.run compact := by
  induction n with
  | zero =>
    intro A b xs
    rw [CompactDescent.run, compact]
    exact identical _
  | succ n ih =>
    intro A b xs
    rw [CompactDescent.run, CompactDescent.advance, compact]
    apply feed
    rintro ⟨k, t⟩
    exact after_same ih A b xs k t

def child (n : ℕ) (xs : Bits) : Option (Answer n × ℕ) := do
  let (s, t) ← CanonicalInput.decode xs
  if h : s.n = n then
    let (a, u) ← compact s.A s.b xs
    return (h ▸ a, t + u)
  else none

theorem child_same (n : ℕ) (xs : Bits) :
    Refines (CompactChild.run n xs) (child n xs) := by
  unfold CompactChild.run child
  apply feed
  rintro ⟨s, t⟩
  dsimp only
  split
  · rename_i he
    subst n
    exact carry id t (compact_same _ s.A s.b xs)
  · exact identical _

def boxed (n : ℕ) (xs : Bits) (prior : ℕ) : Option (Answer n × ℕ) := do
  let p := BoxProgram.routine n
  let (ys, t) ← IndexedCode.compute p xs
  let (a, u) ← child n ys
  return (a, prior + t + u)

theorem boxed_same (n : ℕ) (xs : Bits) (t : ℕ) :
    Refines (GlobalDescent.boxed n xs t) (boxed n xs t) := by
  simp only [GlobalDescent.boxed, boxed, IndexedCode.compute, IndexedCode.exact_run]
  apply feed
  rintro ⟨ys, u⟩
  exact carry id (t + u) (child_same n ys)

def initial {m : ℕ} : {n : ℕ} → Runner m n
  | 0 => CompactDescent.leaf
  | n + 1 => fun A b xs ↦ do
    let (k, t) ← RowClassification.inspect A b xs
    if k = .unbounded then boxed (n + 1) xs t
    else after compact A b xs k t

theorem initial_same (n : ℕ) : Sim (m := m) (n := n) GlobalDescent.run initial := by
  intro A b xs
  cases n with
  | zero =>
    rw [GlobalDescent.run, initial]
    exact identical _
  | succ n =>
    rw [GlobalDescent.run, GlobalDescent.positive, initial]
    apply feed
    rintro ⟨k, t⟩
    dsimp only
    split
    · exact boxed_same _ _ _
    · exact after_same (compact_same _) A b xs k t

open DescentResult Polynomial

theorem finish_same (a : Answer n) {s t : ℕ} (lo : s ≤ t) (hi : t ≤ 3 * s) :
    Refines (finish a s) (finish a t) := by
  cases a with
  | none =>
    intro r c h
    cases h
    exact ⟨_, rfl, lo, hi⟩
  | some r =>
    simp only [finish]
    split
    · apply feed
      intro w a c h
      cases h
      exact ⟨_, rfl, by omega, by omega⟩
    · intro a c h
      cases h
      exact ⟨_, rfl, lo, hi⟩

def run (xs : Bits) : Option ((Σ n, Result n) × ℕ) := do
  let (s, t) ← CanonicalInput.decode xs
  let (a, u) ← initial s.A s.b xs
  let (r, w) ← finish a (t + u)
  return (⟨s.n, r⟩, w)

theorem same (xs : Bits) : Refines (DescentInput.run xs) (run xs) := by
  unfold DescentInput.run run
  apply feed
  rintro ⟨s, t⟩ e d h
  obtain ⟨⟨a, u⟩, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨r, w⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, lo, hi⟩ := initial_same _ _ _ _ hu
  obtain ⟨z, hz, lb, ub⟩ := finish_same a (t := t + v) (s := t + u) (by omega) (by omega) hw
  cases h
  exact ⟨z, by simp [hv, hz], lb, ub⟩

theorem textbook (n : ℕ) : ∃ q : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), ∃ r t,
    run (system A b) = some (⟨n, r⟩, t) ∧ sound A b r ∧
    t + payload r ≤ q.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := DescentInput.textbook n
  refine ⟨3 * p, ?_⟩
  intro m A b
  obtain ⟨r, t, ht, hs, hb⟩ := hp A b
  obtain ⟨u, hu, _, hi⟩ := same _ ht
  refine ⟨r, u, hu, hs, ?_⟩
  rw [eval_mul, eval_ofNat]
  omega

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  constructor
  · intro hn
    rw [← DescentInput.malformed]
    cases h : DescentInput.run xs with
    | none => rfl
    | some p =>
      obtain ⟨r, t⟩ := p
      obtain ⟨_, hu, _⟩ := same _ h
      rw [hn] at hu
      contradiction
  · intro h
    rw [← CanonicalInput.agrees] at h
    simp [run, Option.map_eq_none_iff.mp h]

end FlatnessBits.StackDescent
